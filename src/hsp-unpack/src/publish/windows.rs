//! DIR and every folder on the way to it are held open without `FILE_SHARE_DELETE`, from the root
//! down, so none of them can be renamed, deleted or replaced by a junction while files are written.
//! A file is also held open inside DIR, which keeps it from being empty, since Windows can turn an
//! empty folder into a junction. Files are then written by the path without links that this holds.
//!
//! The new content of a file that is replaced can be as private as the old one. So the temporary file
//! is created with the owner and the access list of the old file, and what it got is read back before
//! anything is written to it. An old file whose owner or access list a new one can't get is left as
//! it was. A file is created with every entry as its own, so once it is complete it gets the list as
//! the old file has it, with the marks of what came from the folder.
//!
//! A file is replaced with `ReplaceFileW`, which keeps its access list, creation time and named
//! streams, but not its owner. Windows doesn't promise that it is atomic, so it always gets a
//! backup name, and the old file goes back to its name when it fails. The backup is removed only once
//! the new file is known to be the one that was written here and to have what the old one had.
//!
//! A volume where Windows doesn't tell the final path of a folder, as some RAM disks and network
//! shares, isn't written to.

use std::cell::Cell;
use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::windows::fs::{FileTypeExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use win_security::{Identity, Security, create_new, give_access, identity, move_new, security};

use super::{changed, create_free, not_kept};

const SHARE_READ_AND_WRITE: u32 = 0x1 | 0x2;
const FLAG_DELETE_ON_CLOSE: u32 = 0x0400_0000;
const FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
const FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
const GENERIC_READ: u32 = 0x8000_0000;
const GENERIC_WRITE: u32 = 0x4000_0000;
const DELETE: u32 = 0x0001_0000;
const READ_CONTROL: u32 = 0x0002_0000;
const WRITE_DAC: u32 = 0x0004_0000;
const READ_ATTRIBUTES: u32 = 0x80;
const ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
const ATTRIBUTE_ENCRYPTED: u32 = 0x4000;
/// The hidden, system and not content indexed attributes, which the new file is created with.
const KEPT_ATTRIBUTES: u32 = 0x2 | 0x4 | 0x2000;
const ERROR_INVALID_OWNER: i32 = 1307;
const ERROR_PRIVILEGE_NOT_HELD: i32 = 1314;
/// What a message calls the part of the security of a file that isn't its owner.
const ACCESS: &str = "access list";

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
    /// `None` on a file system that has no such thing.
    security: Option<Security>,
    /// Open only to be asked about, which `ReplaceFileW` allows, so no other file gets its identity
    /// while the new one is written.
    held: File,
}

/// Which file a temporary one is.
pub struct Made(Identity);

/// Which file one is, and what changes when it is written to.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Found {
    identity: Identity,
    size: u64,
    written: u64,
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
        // that runs. The rights are the ones that `ReplaceFileW` needs, so a file that it would refuse
        // is refused before anything is written.
        let file = OpenOptions::new()
            .access_mode(GENERIC_READ | GENERIC_WRITE | DELETE)
            .share_mode(0)
            .custom_flags(FLAG_OPEN_REPARSE_POINT)
            .open(&path)?;
        check_is_file(&file.metadata()?)?;
        // While `file` is open nobody can take its name, so this is the same file.
        let held = look(&path)?;
        drop(file);
        let found = tell(&held)?;
        if found.attributes & ATTRIBUTE_ENCRYPTED != 0 {
            // The new content would be on the disk as it is until `ReplaceFileW` encrypts it.
            return Err(in_the_way("a file that Windows encrypts"));
        }
        let security = security(&held).map_err(|error| not_kept(ACCESS, error))?;
        Ok(Some(Old {
            found,
            security,
            held,
        }))
    }

    /// Creates a temporary file. One that is for the place of `old` is as closed as it is from the
    /// start.
    pub fn create(&self, name: &str, old: Option<&Old>) -> io::Result<(File, Made)> {
        let path = self.path.join(name);
        let Some(old) = old else {
            let file = create_new(&path, None, 0)?;
            let made = Made(identity(&file)?);
            return Ok((file, made));
        };
        let attributes = old.found.attributes & KEPT_ATTRIBUTES;
        let created = create_new(&path, old.security.as_ref(), attributes);
        let file = created.map_err(|error| match error.raw_os_error() {
            Some(ERROR_INVALID_OWNER) => not_kept("owner", error),
            Some(ERROR_PRIVILEGE_NOT_HELD) => not_kept(ACCESS, error),
            _ => error,
        })?;
        // Windows doesn't say when it gives a file something else than what was asked for.
        let made = Made(identity(&file)?);
        if let Err(error) = check_is_as_closed(&file, old) {
            drop(file);
            // It is empty, and there is nothing more to do about a file that can't be removed.
            let _ = self.remove(name, &made);
            return Err(error);
        }
        Ok((file, made))
    }

    pub fn commit(
        &self,
        file: File,
        temporary: &str,
        name: &str,
        old: Option<Old>,
        next: &Cell<u32>,
    ) -> io::Result<()> {
        let Some(old) = old else {
            drop(file);
            return self.place_new(temporary, name);
        };
        let path = self.path.join(name);
        // Until `file` is closed nobody else can open the new content. Someone who may no longer open
        // the old file may still be let in by the access list that the new one was created with.
        if let Err(error) = check_is_unchanged(&path, &old) {
            empty(&file);
            return Err(error);
        }
        // While `file` is open nobody can take its name, so this is the same file.
        let from = self.path.join(temporary);
        let made = match &old.security {
            None => look(&from)?,
            Some(security) => {
                let made = open_to_give(&from)?;
                give(&made, security)?;
                made
            }
        };
        drop(file);
        check_is_unchanged(&path, &old)?;
        self.replace(temporary, &made, name, old, next)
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

    /// `made` is the temporary file.
    fn replace(
        &self,
        temporary: &str,
        made: &File,
        name: &str,
        old: Old,
        next: &Cell<u32>,
    ) -> io::Result<()> {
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
        if let Err(error) = win_security::replace(&to, &from, &aside) {
            return Err(put_back(&aside, &to, &old.held, error));
        }
        check_is_placed(&to, made, &aside)?;
        if let Err(error) = keep(made, &old) {
            return Err(undo(&from, (&to, made), (&aside, &old.held), error));
        }
        discard(&aside, old)
    }

    /// Removes a temporary file, unless its name is of another file by now.
    pub fn remove(&self, name: &str, made: &Made) -> io::Result<()> {
        let path = self.path.join(name);
        if identity(&open_only(&path, READ_ATTRIBUTES)?)? != made.0 {
            return Err(changed());
        }
        fs::remove_file(path)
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
    let is_old = is_file_at(backup, &old.held);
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
/// back, unless another file took it, and then the error says where it is. `old` is the old file,
/// and nothing else is moved.
fn put_back(backup: &Path, to: &Path, old: &File, failed: io::Error) -> io::Error {
    let is_old = |path| is_file_at(path, old).unwrap_or(false);
    if is_old(to) || is_old(backup) && move_new(backup, to).is_ok() {
        return failed;
    }
    let place = if is_old(backup) {
        format!("The old file is now {}", name_of(backup))
    } else {
        "Another program moved the old file, which isn't under its name".to_owned()
    };
    io::Error::new(failed.kind(), format!("{failed}. {place}"))
}

/// Takes back a replacement that `ReplaceFileW` made. The new file goes back to its temporary name,
/// and the old one to its own. Each path comes with the file that has to be there to be moved.
fn undo(
    temporary: &Path,
    (to, made): (&Path, &File),
    (backup, old): (&Path, &File),
    failed: io::Error,
) -> io::Error {
    let moved = match is_file_at(to, made) {
        Ok(true) => move_new(to, temporary),
        Ok(false) => Err(io::Error::other("another program put a file there")),
        Err(error) => Err(error),
    };
    match moved {
        Ok(()) => put_back(backup, to, old, failed),
        Err(error) => {
            let message = format!(
                "{failed}. But the replacement can't be taken back: {error}. What was there before \
                 is now {}",
                name_of(backup)
            );
            io::Error::new(failed.kind(), message)
        }
    }
}

/// Takes the content out of a temporary file that isn't going to be used, before it is closed. There
/// is a moment between that and its removal, in which someone who lost access to the old file could
/// open it.
pub fn empty(file: &File) {
    // It is removed anyway.
    let _ = file.set_len(0);
}

/// Fails if the file at a path isn't the old one any more, or changed.
fn check_is_unchanged(path: &Path, old: &Old) -> io::Result<()> {
    let is_unchanged = match look(path) {
        Ok(now) => tell(&now)? == old.found && security(&now)? == old.security,
        Err(error) if error.kind() == io::ErrorKind::NotFound => false,
        Err(error) => return Err(error),
    };
    if is_unchanged { Ok(()) } else { Err(changed()) }
}

fn open_to_give(path: &Path) -> io::Result<File> {
    let rights = READ_CONTROL | READ_ATTRIBUTES | WRITE_DAC;
    open_only(path, rights).map_err(|error| not_kept(ACCESS, error))
}

/// Gives a file an access list as another one has it, and reads it back.
fn give(new: &File, old: &Security) -> io::Result<()> {
    give_access(new, old).map_err(|error| not_kept(ACCESS, error))?;
    check_security(new, Some(old), Security::eq)
}

/// Once the new file is in place, sees that it has what the old one has now. `ReplaceFileW` can write
/// the access list with other marks of what came from the folder, so it is given again then.
fn keep(new: &File, old: &Old) -> io::Result<()> {
    let now = security(&old.held).map_err(|error| not_kept(ACCESS, error))?;
    if let Some(now) = &now
        && check_security(new, Some(now), Security::eq).is_err()
    {
        give(new, now)?;
    }
    check_is_kept(new, old)
}

/// Before anything is written, fails if the new file lets others in than the old one does.
fn check_is_as_closed(new: &File, old: &Old) -> io::Result<()> {
    let is_same = |new: &Security, old: &Security| new.is_as_closed_as(old);
    check_security(new, old.security.as_ref(), is_same)?;
    check_attributes(new.metadata()?.file_attributes(), old.found.attributes)
}

/// Once it is in place, fails if the new file doesn't have what the old one has now, also of what
/// comes from the folder.
fn check_is_kept(new: &File, old: &Old) -> io::Result<()> {
    let now = security(&old.held).map_err(|error| not_kept(ACCESS, error))?;
    check_security(new, now.as_ref(), Security::eq)?;
    let [new, old] = [new, &old.held].map(|file| file.metadata().map(|now| now.file_attributes()));
    let (new, old) = (new?, old?);
    if new & ATTRIBUTE_ENCRYPTED != old & ATTRIBUTE_ENCRYPTED {
        return Err(not_kept("encryption", another()));
    }
    check_attributes(new, old)
}

fn check_security(
    new: &File,
    old: Option<&Security>,
    is_same: impl Fn(&Security, &Security) -> bool,
) -> io::Result<()> {
    let new = security(new).map_err(|error| not_kept(ACCESS, error))?;
    let what = match (&new, old) {
        (None, None) => return Ok(()),
        (Some(new), Some(old)) if is_same(new, old) => return Ok(()),
        (Some(new), Some(old)) if !new.has_owner_of(old) => "owner",
        _ => ACCESS,
    };
    // The log of the tests has to tell what Windows did even when it is put right after that. This
    // isn't captured.
    #[cfg(test)]
    {
        use std::io::Write;
        let _ = writeln!(io::stderr(), "WINDOWS GAVE {new:?}\n         FOR {old:?}");
    }
    Err(not_kept(what, another()))
}

/// The folder can give a file more attributes, but none of the old ones may be missing.
fn check_attributes(new: u32, old: u32) -> io::Result<()> {
    if old & KEPT_ATTRIBUTES & !new != 0 {
        return Err(not_kept("attributes", another()));
    }
    Ok(())
}

fn another() -> io::Error {
    io::Error::other("Windows gave it another")
}

/// Fails if the file at `to` isn't `made`, which happens when someone swaps the temporary file once
/// it is closed.
fn check_is_placed(to: &Path, made: &File, backup: &Path) -> io::Result<()> {
    if is_file_at(to, made).unwrap_or(false) {
        return Ok(());
    }
    let message = format!(
        "another program changed the output, so what is there isn't what was written. What was there \
         before is now {}",
        name_of(backup)
    );
    Err(io::Error::other(message))
}

/// Whether the file at a path is one that is open.
fn is_file_at(path: &Path, file: &File) -> io::Result<bool> {
    Ok(identity(&open_only(path, READ_ATTRIBUTES)?)? == identity(file)?)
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
    Err(in_the_way(kind))
}

fn in_the_way(kind: &str) -> io::Error {
    io::Error::other(format!("{kind} is there, which extract doesn't write over"))
}

/// Opens what is at a path, even if it is a link, only to ask about it.
fn look(path: &Path) -> io::Result<File> {
    open_only(path, READ_CONTROL | READ_ATTRIBUTES)
}

/// Opens what is at a path, even if it is a link, without its content. That gets in the way of
/// nobody, and nobody can keep it from happening by having the file open.
fn open_only(path: &Path, rights: u32) -> io::Result<File> {
    OpenOptions::new()
        .access_mode(rights)
        .custom_flags(FLAG_OPEN_REPARSE_POINT | FLAG_BACKUP_SEMANTICS)
        .open(path)
}

/// What Windows tells about an open file.
fn tell(file: &File) -> io::Result<Found> {
    let found = file.metadata()?;
    Ok(Found {
        identity: identity(file)?,
        size: found.file_size(),
        written: found.last_write_time(),
        attributes: found.file_attributes(),
    })
}

/// These only run on Windows. They check what the module says that the handles and `ReplaceFileW`
/// do, which its documentation alone doesn't prove.
#[cfg(test)]
mod tests {
    use std::io::Write;
    use std::os::windows::fs::{FileTimesExt, symlink_file};
    use std::process::{Command, Stdio};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::{Duration, SystemTime};

    use win_security::accounts::{self, Account};

    use super::*;
    use crate::publish::{Folder as Output, temporary_name};

    /// A folder of one test, with an input and an output folder, which is removed at the end.
    struct Scratch {
        root: PathBuf,
        input: PathBuf,
        out: PathBuf,
    }

    impl Scratch {
        fn new(test: &str) -> Self {
            let name = format!("publish-{}-{test}", std::process::id());
            Self::at(std::env::temp_dir().join(name))
        }

        /// One that other accounts can reach and read, which the temporary folder of an account
        /// isn't.
        fn shared(test: &str) -> Self {
            let drive = std::env::var("SystemDrive").unwrap();
            let name = format!("hsp-unpack-tests-{}-{test}", std::process::id());
            let root = PathBuf::from(drive + r"\").join(name);
            fs::create_dir(&root).unwrap();
            let own = format!("{}:(OI)(CI)F", own_name());
            let grants = [ADMINISTRATORS_ALL, &own, "*S-1-1-0:(OI)(CI)(RX)"];
            icacls(&root, &["/inheritance:r", "/grant:r"], &grants);
            Self::at(root)
        }

        fn at(root: PathBuf) -> Self {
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

    const ADMINISTRATORS_ALL: &str = "*S-1-5-32-544:(OI)(CI)F";

    /// The account that runs the tests, as icacls takes it.
    fn own_name() -> String {
        run("whoami", &[]).trim().to_owned()
    }

    fn icacls(path: &Path, change: &[&str], who: &[&str]) {
        let mut args = vec![path.as_os_str()];
        args.extend(change.iter().chain(who).map(std::ffi::OsStr::new));
        run("icacls", &args);
    }

    /// Leaves a file only to who runs the tests and to administrators.
    fn restrict(path: &Path) {
        let own = format!("{}:F", own_name());
        let grants = ["*S-1-5-32-544:F", &own];
        icacls(path, &["/inheritance:r", "/grant:r"], &grants);
    }

    /// What a script of Windows PowerShell prints. It may only use .NET, since the modules, as the
    /// one of Get-Acl, aren't found when PowerShell 7 started the tests.
    fn dotnet(script: &str) -> String {
        let args = ["-NoProfile", "-NonInteractive", "-Command", script];
        run("powershell", &args.map(std::ffi::OsStr::new))
            .trim()
            .to_owned()
    }

    /// The owner, the group and the access list of a file, asked without the code under test. An
    /// entry of the folder has ID, and a list that takes none of them has P.
    fn sddl(path: &Path) -> String {
        dotnet(&format!(
            "$parts = 'Owner,Group,Access'; \
             [IO.File]::GetAccessControl('{}', $parts).GetSecurityDescriptorSddlForm($parts)",
            path.display()
        ))
    }

    fn security_at(path: &Path) -> Security {
        let found = security(&look(path).unwrap()).unwrap();
        found.unwrap_or_else(|| unreachable!("the folder of the tests has no security"))
    }

    /// The paths of the temporary files in a folder.
    fn temporary_files(folder: &Path) -> Vec<PathBuf> {
        let entries = fs::read_dir(folder).into_iter().flatten().flatten();
        let paths = entries.map(|entry| entry.path());
        paths
            .filter(|path| path.extension().is_some_and(|kind| kind == "part"))
            .collect()
    }

    fn account(role: &str) -> Account {
        // Names of accounts have up to 20 characters.
        let name = format!("hspt-{:x}-{role}", std::process::id());
        let made = Account::create(&name);
        made.unwrap_or_else(|error| {
            panic!("making the account {name} needs an administrator: {error}")
        })
    }

    /// Tries to read a file as an account and gives the code of the error.
    fn try_to_read(who: &Account, path: &Path) -> Result<(), Option<i32>> {
        let opened = who.run(|| File::open(path)).unwrap();
        opened.map(drop).map_err(|error| error.raw_os_error())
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
        let [out, err] = [done.stdout, done.stderr].map(|text| {
            // What the programs of Windows print in the code page of the machine is only compared.
            String::from_utf8_lossy(&text).into_owned()
        });
        assert!(done.status.success(), "{program} failed: {out}{err}");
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
        let to = scratch.old("to");
        let backup = scratch.out.join("backup");
        let old = look(&to).unwrap();
        let put_back = || put_back(&backup, &to, &old, io::Error::other("it failed")).to_string();

        // The call left everything in place.
        assert_eq!(put_back(), "it failed");

        fs::rename(&to, &backup).unwrap();
        assert_eq!(put_back(), "it failed");
        assert_eq!(names(&scratch.out), ["to"]);

        fs::rename(&to, &backup).unwrap();
        fs::write(&to, "someone").unwrap();
        assert_eq!(put_back(), "it failed. The old file is now backup");
        assert_eq!((&*text_of(&backup), &*text_of(&to)), ("old", "someone"));

        // What someone put under the name of the backup isn't given the name of the old file.
        fs::remove_file(&to).unwrap();
        fs::rename(&backup, scratch.out.join("aside")).unwrap();
        fs::write(&backup, "someone").unwrap();
        let message = "it failed. Another program moved the old file, which isn't under its name";
        assert_eq!(put_back(), message);
        assert_eq!(names(&scratch.out), ["aside", "backup"]);
    }

    #[test]
    fn a_temporary_name_that_another_file_took_is_left_alone() {
        let scratch = Scratch::new("taken");
        let folder = super::Folder::open(&scratch.out, &Cell::new(0)).unwrap();
        let (file, made) = folder.create("temporary", None).unwrap();
        drop(file);
        let temporary = scratch.out.join("temporary");
        fs::rename(&temporary, scratch.out.join("aside")).unwrap();
        fs::write(&temporary, "someone").unwrap();
        assert_eq!(
            error(folder.remove("temporary", &made)),
            changed().to_string()
        );
        assert_eq!(text_of(&temporary), "someone");
        fs::remove_file(&temporary).unwrap();
        fs::rename(scratch.out.join("aside"), &temporary).unwrap();
        folder.remove("temporary", &made).unwrap();
        assert!(!temporary.exists(), "the temporary file stayed");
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
            let made = look(&scratch.out.join(&temporary)).unwrap();
            let done = match name {
                "new" => folder.place_new(&temporary, name),
                _ => folder.replace(&temporary, &made, name, old.take().unwrap(), &next),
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
        run("compact", &["/C".as_ref(), "/Q".as_ref(), old.as_os_str()]);
        let marks = ["+H", "+S", "+I"].map(std::ffi::OsStr::new);
        run("attrib", &[&marks[..], &[old.as_os_str()]].concat());
        let access = run("icacls", &[old.as_os_str()]);
        assert!(access.contains("Everyone") || access.contains("(R)"));

        scratch.publish("old", "new").unwrap();

        assert_eq!(text_of(&old), "new");
        let found = fs::metadata(&old).unwrap();
        assert_eq!(found.created().unwrap(), long_ago, "creation time");
        // 0x800 is compressed, which `ReplaceFileW` keeps.
        let (kept, got) = (KEPT_ATTRIBUTES | 0x800, found.file_attributes());
        assert_eq!(got & kept, kept, "the attributes are {got:#x}");
        assert_eq!(text_of(&stream("Zone.Identifier")), zone);
        assert_eq!(text_of(&stream("note")), "kept");
        assert_eq!(run("icacls", &[old.as_os_str()]), access, "access list");
        assert_eq!(names(&scratch.out), ["old"]);
    }

    #[test]
    fn a_replaced_file_keeps_its_owner_and_access_list() {
        let scratch = Scratch::new("access");
        let own = own_name();
        let grant = format!("{own}:F");
        let cases: [(&str, &[&str]); 8] = [
            ("all of the folder", &[]),
            ("one more", &["/grant", "*S-1-1-0:(R)"]),
            ("one denied", &["/deny", "*S-1-5-7:(R)"]),
            (
                "nothing of the folder",
                &["/inheritance:r", "/grant:r", &grant],
            ),
            ("copied from the folder", &["/inheritance:d"]),
            ("a low label", &["/setintegritylevel", "Low"]),
            ("owned by the user", &["/setowner", &own]),
            ("owned by administrators", &["/setowner", "*S-1-5-32-544"]),
        ];
        // Every case is told, since the ones that fail together say why.
        let mut failures = Vec::new();
        for (name, change) in cases {
            let old = scratch.old(name);
            if !change.is_empty() {
                icacls(&old, change, &[]);
            }
            let (before, held) = (sddl(&old), security_at(&old));
            let mut while_written = None;
            let done = scratch.publish_with(name, |mut file| {
                let found = temporary_files(&scratch.out);
                while_written = Some((found.len(), security_at(&found[0]), sddl(&found[0])));
                file.write_all(b"new")
            });
            let (count, given, told) = while_written.unwrap();
            let (after, got) = (sddl(&old), security_at(&old));
            let is_right = done.is_ok()
                && text_of(&old) == "new"
                && (&after, &got) == (&before, &held)
                && count == 1
                && given.is_as_closed_as(&held)
                && told.contains("D:P")
                && !told.contains("ID;");
            if !is_right {
                failures.push(format!(
                    "{name}: {done:?}, with {count} temporary files\n  old {before}\n      {held:?}\n  \
                     temporary {told}\n      {given:?}\n  new {after}\n      {got:?}"
                ));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
        assert_eq!(names(&scratch.out).len(), cases.len());
    }

    /// Whatever `ReplaceFileW` does to the marks, a list that differs is given again.
    #[test]
    fn an_access_list_with_other_marks_is_given_again() {
        let scratch = Scratch::new("marks");
        scratch.old("old");
        let Ready { old, made, .. } = Ready::new(&scratch);
        // Every entry of this one is its own, and the ones of the old file are of the folder.
        let held = security(&old.held).unwrap().unwrap();
        let given = security(&made).unwrap().unwrap();
        assert!(given != held && given.is_as_closed_as(&held), "{given:?}");
        keep(&made, &old).unwrap();
        assert_eq!(security(&made).unwrap().unwrap(), held);
    }

    /// The descriptor of a file with this access list, which is empty or isn't there. Whoever makes
    /// the file is its owner.
    fn descriptor_with(list: &[u8]) -> Security {
        // The revision, the marks for an access list and for this format, and where the owner, the
        // group, the audit list and the access list start.
        let mut bytes = vec![1, 0, 0x04, 0x80];
        let start = if list.is_empty() { 0 } else { 20 };
        bytes.extend([0, 0, 0, start].map(u32::to_le_bytes).as_flattened());
        bytes.extend(list);
        Security::parse(&bytes).unwrap()
    }

    #[test]
    fn a_file_without_an_access_list_or_with_an_empty_one_is_not_opened_or_closed() {
        let scratch = Scratch::new("none");
        let open = scratch.out.join("open");
        let made = create_new(&open, Some(&descriptor_with(&[])), 0).unwrap();
        drop(made);
        let before = security_at(&open);
        assert!(
            format!("{before:?}").contains("access for everyone"),
            "{before:?}"
        );
        scratch.publish("open", "new").unwrap();
        assert_eq!(security_at(&open), before);
        assert_eq!(text_of(&open), "new");

        // Nobody can write to this one, and only its owner can look at its access list.
        let closed = scratch.out.join("closed");
        let empty = descriptor_with(&[2, 0, 8, 0, 0, 0, 0, 0]);
        let made = create_new(&closed, Some(&empty), 0).unwrap();
        // Only this handle can tell, since opening a file by its path also asks to wait for it, which
        // the empty list doesn't let its owner do.
        let before = security(&made).unwrap().unwrap();
        assert!(format!("{before:?}").contains("access []"), "{before:?}");
        drop(made);
        let done = scratch.publish("closed", "new");
        assert_eq!(done.unwrap_err().raw_os_error(), Some(5), "closed");
        let opened = File::open(&closed).map(drop);
        assert_eq!(opened.unwrap_err().raw_os_error(), Some(5), "closed");
        assert_eq!(names(&scratch.out), ["closed", "open"]);
    }

    #[test]
    fn an_owner_that_can_not_be_given_leaves_the_old_file() {
        let scratch = Scratch::new("system");
        let old = scratch.old("old");
        icacls(&old, &["/setowner", "*S-1-5-18"], &[]);
        let before = sddl(&old);
        assert!(before.starts_with("O:SY"), "{before}");
        let done = scratch.publish("old", "new");
        // Someone with the privilege to restore files enabled can give it.
        assert_eq!(sddl(&old), before, "{done:?}");
        assert_eq!(names(&scratch.out), ["old"], "{done:?}");
        if done.is_ok() {
            assert_eq!(text_of(&old), "new");
            return;
        }
        let message = error(done);
        let expected = "a new file can't keep the owner of the old one";
        assert!(message.starts_with(expected), "{message}");
        assert_eq!(text_of(&old), "old");
    }

    #[test]
    fn a_change_of_the_owner_or_the_access_list_meanwhile_is_seen() {
        let scratch = Scratch::new("access-changes");
        let own = own_name();
        let changes: [&[&str]; 3] = [
            &["/grant", "*S-1-1-0:(R)"],
            &["/inheritance:d"],
            &["/setowner", "*S-1-5-18"],
        ];
        let mut failures = Vec::new();
        for change in changes {
            let old = scratch.old("old");
            icacls(&old, &["/setowner", &own], &[]);
            let done = scratch.publish_with("old", |mut file| {
                icacls(&old, change, &[]);
                file.write_all(b"new")
            });
            let is_seen = matches!(&done, Err(error) if error.to_string() == changed().to_string());
            let left = names(&scratch.out);
            if !is_seen || text_of(&old) != "old" || left != ["old"] {
                failures.push(format!("{change:?}: {done:?}, which leaves {left:?}"));
            }
            fs::remove_file(&old).unwrap();
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    }

    /// The rest of these begin right before `ReplaceFileW`, after the last look at the old file.
    struct Ready {
        folder: super::Folder,
        old: Old,
        temporary: PathBuf,
        made: File,
    }

    impl Ready {
        fn new(scratch: &Scratch) -> Self {
            let folder = super::Folder::open(&scratch.out, &Cell::new(0)).unwrap();
            let old = folder.existing("old", &scratch.input).unwrap().unwrap();
            let (mut file, _) = folder.create("temporary", Some(&old)).unwrap();
            file.write_all(b"new").unwrap();
            let temporary = scratch.out.join("temporary");
            let made = open_to_give(&temporary).unwrap();
            Self {
                folder,
                old,
                temporary,
                made,
            }
        }

        fn replace(self) -> io::Result<()> {
            let next = Cell::new(100);
            let Self { folder, old, .. } = self;
            folder.replace("temporary", &self.made, "old", old, &next)
        }
    }

    #[test]
    fn an_access_list_that_changes_at_the_last_moment_is_the_one_that_stays() {
        let scratch = Scratch::new("late-access");
        let old = scratch.old("old");
        let ready = Ready::new(&scratch);
        icacls(&old, &["/grant", "*S-1-1-0:(R)"], &[]);
        let before = sddl(&old);
        ready.replace().unwrap();
        assert_eq!(text_of(&old), "new");
        assert_eq!(sddl(&old), before);
        assert_eq!(names(&scratch.out), ["old"]);
    }

    /// `ReplaceFileW` doesn't keep the owner, so this shows that it is looked at after it too, and
    /// that the replacement is taken back.
    #[test]
    fn an_owner_that_changes_at_the_last_moment_gives_the_old_file_back() {
        let scratch = Scratch::new("late-owner");
        let old = scratch.old("old");
        let ready = Ready::new(&scratch);
        let temporary = ready.temporary.clone();
        icacls(&old, &["/setowner", "*S-1-5-18"], &[]);
        let before = sddl(&old);
        let message = error(ready.replace());
        let expected = "a new file can't keep the owner of the old one";
        assert!(message.starts_with(expected), "{message}");
        assert_eq!(text_of(&old), "old", "{message}");
        assert_eq!(sddl(&old), before, "{message}");
        assert_eq!(text_of(&temporary), "new");
        assert_eq!(names(&scratch.out), ["old", "temporary"]);
    }

    #[test]
    fn a_replacement_that_can_not_be_taken_back_says_where_the_old_file_is() {
        let scratch = Scratch::new("undo");
        let [new, to, backup] = ["new", "to", "backup"].map(|name| scratch.old(name));
        let [made, old] = [&to, &backup].map(|path| look(path).unwrap());
        let undo = || {
            let failed = io::Error::other("it differs");
            undo(&new, (&to, &made), (&backup, &old), failed).to_string()
        };
        let check = |message: String| {
            assert!(
                message.starts_with("it differs. But the replacement can't be taken back: ")
                    && message.ends_with("What was there before is now backup"),
                "{message}"
            );
            assert_eq!(names(&scratch.out), ["backup", "new", "to"]);
        };
        // The temporary name is taken again, so the new file can't go back to it.
        check(undo());

        // A file that someone put in place of the new one isn't moved.
        fs::remove_file(&new).unwrap();
        fs::rename(&to, scratch.root.join("aside")).unwrap();
        fs::write(&to, "someone").unwrap();
        let message = undo();
        assert_eq!(text_of(&to), "someone", "{message}");
        fs::write(&new, "new").unwrap();
        check(message);
    }

    #[test]
    fn a_temporary_file_that_is_swapped_is_not_taken_for_the_new_one() {
        let scratch = Scratch::new("swapped");
        let old = scratch.old("old");
        let ready = Ready::new(&scratch);
        let temporary = ready.temporary.clone();
        fs::rename(&temporary, scratch.root.join("aside")).unwrap();
        fs::write(&temporary, "someone").unwrap();
        let message = error(ready.replace());
        let backup = temporary_name(100, "old");
        let expected =
            "another program changed the output, so what is there isn't what was written";
        assert!(
            message.starts_with(expected) && message.ends_with(&backup),
            "{message}"
        );
        assert_eq!(text_of(&scratch.out.join(&backup)), "old");
        assert_eq!(text_of(&old), "someone");
    }

    #[test]
    fn attributes_that_are_missing_are_seen_and_others_are_not_in_the_way() {
        for (new, old, is_kept) in [
            (0, 0, true),
            (0x20, 0x80, true),
            (0x2022, 0x2022, true),
            // The folder can give a mark that the old file doesn't have.
            (0x2020, 0x20, true),
            (0x20, 0x22, false),
            (0x2, 0x6, false),
            (0x6, 0x2006, false),
        ] {
            let done = check_attributes(new, old);
            assert_eq!(done.is_ok(), is_kept, "{new:#x} for {old:#x}");
        }
    }

    #[test]
    fn a_file_that_windows_encrypts_is_refused() {
        let scratch = Scratch::new("encrypted");
        let old = scratch.old("old");
        let made = Command::new("cipher").arg("/E").arg(&old).output().unwrap();
        let attributes = fs::metadata(&old).unwrap().file_attributes();
        if attributes & ATTRIBUTE_ENCRYPTED == 0 {
            // Not every Windows can encrypt files. This isn't captured, so the log tells it.
            let out = String::from_utf8_lossy(&made.stdout);
            let _ = writeln!(
                io::stderr(),
                "NOT TESTED, cipher encrypts nothing here: {out}"
            );
            return;
        }
        let done = scratch.publish("old", "new");
        let message = "a file that Windows encrypts is there, which extract doesn't write over";
        assert_eq!(error(done), message);
        assert_eq!(text_of(&old), "old");
        assert_eq!(names(&scratch.out), ["old"]);
    }

    #[test]
    fn a_long_path_and_a_name_outside_of_the_first_plane_are_replaced() {
        let scratch = Scratch::new("long");
        let parts = [(); 5].map(|()| "a".repeat(60));
        let deep = scratch.out.join(parts.iter().collect::<PathBuf>());
        fs::create_dir_all(&deep).unwrap();
        let name = "\u{1f600}\u{65e5}.txt";
        fs::write(deep.join(name), "old").unwrap();
        let output = Output::open(&deep).unwrap();
        let fill = |mut file: &File| file.write_all(b"new");
        let done = output.publish(name, &scratch.input, |error| error, fill);
        done.unwrap();
        drop(output);
        assert_eq!(text_of(&deep.join(name)), "new");
        assert_eq!(names(&deep), [name]);
    }

    /// Other tests run beside this one and open files too, so only many handles are a leak.
    #[test]
    fn no_handle_stays_open() {
        const ROUNDS: usize = 400;
        let scratch = Scratch::new("handles");
        scratch.old("old");
        let id = std::process::id();
        let script = format!("[Diagnostics.Process]::GetProcessById({id}).HandleCount");
        let count = || dotnet(&script).parse::<usize>().unwrap();
        let before = count();
        for _ in 0..ROUNDS {
            scratch.publish("old", "new").unwrap();
            let done = scratch.publish_with("old", |_| Err(io::Error::other("the input ended")));
            assert_eq!(error(done), "the input ended");
            assert!(scratch.publish("old\0", "new").is_err());
        }
        let after = count();
        assert!(
            after < before + ROUNDS / 2,
            "{before} handles before and {after} after {ROUNDS} rounds"
        );
    }

    #[test]
    fn another_account_never_opens_the_new_content_of_a_restricted_file() {
        if !accounts::are_allowed() {
            return;
        }
        let scratch = Scratch::shared("reader");
        let reader = account("reader");
        let (restricted, open) = (scratch.old("restricted"), scratch.old("open"));
        restrict(&restricted);
        // What makes the rest worth something: the account reaches the folder and reads there.
        assert_eq!(try_to_read(&reader, &open), Ok(()), "the open file");
        // 5 is ERROR_ACCESS_DENIED.
        assert_eq!(try_to_read(&reader, &restricted), Err(Some(5)));

        // It tries all the time on another thread, from before the temporary file is there, and
        // also at known moments while it is written.
        let is_done = AtomicBool::new(false);
        let mut tried = Vec::new();
        let (done, watched) = std::thread::scope(|scope| {
            let watch = scope.spawn(|| {
                let mut seen = std::collections::BTreeMap::new();
                while !is_done.load(Ordering::Relaxed) {
                    for name in fs::read_dir(&scratch.out).into_iter().flatten().flatten() {
                        let path = name.path();
                        if path != open && !path.extension().is_some_and(|kind| kind == "lock") {
                            let kind = path.extension().map(|kind| kind.to_owned());
                            *seen.entry((kind, try_to_read(&reader, &path))).or_insert(0) += 1;
                        }
                    }
                }
                seen
            });
            let done = scratch.publish_with("restricted", |mut file| {
                for _ in 0..200 {
                    let found = temporary_files(&scratch.out);
                    tried.extend(found.iter().map(|path| try_to_read(&reader, path)));
                    file.write_all(&[b'n'; 4096])?;
                }
                Ok(())
            });
            is_done.store(true, Ordering::Relaxed);
            (done, watch.join().unwrap())
        });
        done.unwrap();
        assert_eq!(tried, [Err(Some(5)); 200], "while it was written");
        // 2 is ERROR_FILE_NOT_FOUND, of a name that is gone when it is opened. 32, of a file that is
        // open, would say that only that kept the account out.
        let is_expected = |code: &Result<(), _>| [Err(Some(5)), Err(Some(2))].contains(code);
        assert!(
            watched.keys().all(|(_, code)| is_expected(code)),
            "{watched:?}"
        );
        assert_eq!(try_to_read(&reader, &restricted), Err(Some(5)));
        assert_eq!(fs::metadata(&restricted).unwrap().len(), 200 * 4096);

        // For the open file, only that nobody shares the temporary file is in the way.
        let mut tried = None;
        let done = scratch.publish_with("open", |_| {
            tried = Some(try_to_read(&reader, &temporary_files(&scratch.out)[0]));
            Ok(())
        });
        done.unwrap();
        assert_eq!(tried, Some(Err(Some(32))));
        assert_eq!(try_to_read(&reader, &open), Ok(()));
    }

    /// The temporary file has the access list that the old one had when it was created. Once the old
    /// one is more restricted, it may only be closed without its content.
    #[test]
    fn an_account_that_loses_access_meanwhile_does_not_read_the_new_content() {
        if !accounts::are_allowed() {
            return;
        }
        let scratch = Scratch::shared("revoked");
        let reader = account("revoked");
        let old = scratch.old("old");
        let read = |path: &Path| {
            let read = reader.run(|| fs::read(path)).unwrap();
            read.map_or(0, |bytes| bytes.len())
        };
        assert_eq!(read(&old), 3, "the account can't read the old file");
        let is_done = AtomicBool::new(false);
        let (failures, seen) = std::thread::scope(|scope| {
            let watch = scope.spawn(|| {
                let mut seen = 0;
                while !is_done.load(Ordering::Relaxed) {
                    let found = temporary_files(&scratch.out);
                    seen += found.iter().map(|path| read(path)).sum::<usize>();
                }
                seen
            });
            let mut failures = Vec::new();
            for round in 0..40 {
                // In the odd rounds the input ends early.
                let is_cut = round % 2 == 1;
                let _ = fs::remove_file(&old);
                let _ = fs::write(&old, "old");
                let done = scratch.publish_with("old", |mut file| {
                    restrict(&old);
                    file.write_all(b"new")?;
                    if is_cut {
                        Err(io::Error::other("cut"))
                    } else {
                        Ok(())
                    }
                });
                let expected = if is_cut {
                    "cut".to_owned()
                } else {
                    changed().to_string()
                };
                if !matches!(&done, Err(error) if error.to_string() == expected) {
                    failures.push(format!("round {round}: {done:?}"));
                }
            }
            is_done.store(true, Ordering::Relaxed);
            (failures, watch.join().unwrap())
        });
        assert!(failures.is_empty(), "{}", failures.join("\n"));
        assert_eq!(seen, 0, "the account read the new content");
        assert_eq!(text_of(&old), "old");
    }

    #[test]
    fn a_temporary_file_that_is_not_used_is_emptied_before_it_is_closed() {
        let scratch = Scratch::new("emptied");
        let old = scratch.old("old");
        let folder = super::Folder::open(&scratch.out, &Cell::new(0)).unwrap();
        let found = folder.existing("old", &scratch.input).unwrap();
        let (mut file, _) = folder.create("temporary", found.as_ref()).unwrap();
        file.write_all(b"new").unwrap();
        icacls(&old, &["/grant", "*S-1-1-0:(R)"], &[]);
        let done = folder.commit(file, "temporary", "old", found, &Cell::new(100));
        assert_eq!(error(done), changed().to_string());
        assert_eq!(text_of(&scratch.out.join("temporary")), "");
        assert_eq!(text_of(&old), "old");
    }

    #[test]
    fn an_account_without_privilege_does_not_take_the_file_of_another() {
        if !accounts::are_allowed() {
            return;
        }
        let scratch = Scratch::shared("writer");
        let writer = account("writer");
        let old = scratch.old("old");
        let grant = format!("{}:(OI)(CI)M", writer.name());
        icacls(&scratch.out, &["/grant"], &[&grant]);
        let before = sddl(&old);
        let written = writer.run(|| {
            let opened = OpenOptions::new().append(true).open(&old).map(drop);
            // Its own files are replaced as ever.
            let own = scratch.out.join("own");
            let own = fs::write(&own, "old").and_then(|()| scratch.publish("own", "new"));
            (opened, own, scratch.publish("old", "new"))
        });
        let (opened, own, done) = written.unwrap();
        opened.unwrap_or_else(|error| panic!("the account can't write to the file: {error}"));
        own.unwrap_or_else(|error| panic!("the account can't replace its own file: {error}"));
        assert_eq!(text_of(&scratch.out.join("own")), "new");
        let message = error(done);
        let expected = "a new file can't keep the owner of the old one";
        assert!(message.starts_with(expected), "{message}");
        assert_eq!(text_of(&old), "old");
        assert_eq!(sddl(&old), before);
        assert_eq!(names(&scratch.out), ["old", "own"]);
    }
}
