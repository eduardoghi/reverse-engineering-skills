//! DIR and every folder on the way to it are held open without `FILE_SHARE_DELETE`, from the root
//! down, so none of them can be renamed, deleted or replaced by a junction while files are written.
//! A file is also held open inside DIR, which keeps it from being empty, since Windows can turn an
//! empty folder into a junction. Files are then written by the path without links that this holds.
//!
//! The new content of a file that is replaced can be as private as the old one. So the temporary file
//! is created with the owner and the access list of the old file, and what it has is read back before
//! anything is written to it. An old file whose owner or access list a new one can't get from its
//! creation on is left as it was, as in a folder with an entry for OWNER RIGHTS that doesn't let the
//! owners of its files change their list. Windows takes no descriptor for a new file there.
//!
//! The audit entries take a privilege to read and to give, which isn't asked for. Without it, NTFS, ReFS
//! and a share of Windows still tell that a file has a list for them. An old file with one is left as it
//! was, since a new one only gets the audit entries of the folder. Samba doesn't tell, so an old file
//! without one is only replaced where a file that has one for sure shows it, or on FAT, exFAT and a UDF
//! volume of this machine, which have none.
//!
//! The temporary file stays open and shared with nobody until it has its name, and it is renamed and
//! removed by its handle. So nobody opens it before it is in place, and no other file is taken for
//! it. `ReplaceFileW` isn't used, because it adds what the folder gives now to the access list of the
//! old file, which can let in more people. A file that is renamed keeps what it has, so all that the
//! old one has beside its content is given to the new one before.
//!
//! A volume where Windows doesn't tell the final path of a folder, as some RAM disks and network
//! shares, isn't written to.

use std::cell::Cell;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::windows::ffi::OsStringExt;
use std::os::windows::fs::{FileTimesExt, FileTypeExt, MetadataExt, OpenOptionsExt};
use std::path::{Component, Path, PathBuf, Prefix};

use win_security::{
    Identity, Over, Security, compress, create_new, discard, give_access, has_no_security,
    identity, is_not_supported, is_on_fat, is_on_udf, rename, security, set_attributes, streams,
    tells_of_hidden_entries,
};

use super::{DENIED_TRIES, changed, create_free, not_kept};

const SHARE_READ_AND_WRITE: u32 = 0x1 | 0x2;
const FLAG_DELETE_ON_CLOSE: u32 = 0x0400_0000;
const FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
const FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
const GENERIC_WRITE: u32 = 0x4000_0000;
const DELETE: u32 = 0x0001_0000;
const READ_CONTROL: u32 = 0x0002_0000;
const READ_ATTRIBUTES: u32 = 0x80;
const ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
const ATTRIBUTE_COMPRESSED: u32 = 0x800;
const ATTRIBUTE_ENCRYPTED: u32 = 0x4000;
/// The hidden, system and not content indexed attributes, which the new file gets.
const KEPT_ATTRIBUTES: u32 = 0x2 | 0x4 | 0x2000;
const ERROR_ACCESS_DENIED: i32 = 5;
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
    /// Whether a file of DIR that shows no list for audit entries is known to have none.
    is_told: Cell<bool>,
    /// How many times the file that finds that out was denied.
    denials: Cell<u32>,
}

/// The regular file that is replaced.
pub struct Old {
    /// What Windows told about it before anything was written.
    found: Found,
    /// `None` on a file system that has no such thing.
    security: Option<Security>,
    /// Open only to be asked about, so no other file gets its identity while the new one is written.
    held: File,
}

/// Another handle of a temporary file, to remove it by.
pub struct Made(File);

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
            is_told: Cell::new(false),
            denials: Cell::new(0),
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
        // that runs. Whoever can't write to it and delete it doesn't replace it either. Reading isn't
        // asked for, since only a named stream is read, and an antivirus can scan all of a file
        // before it lets one open it to read.
        let file = OpenOptions::new()
            .access_mode(GENERIC_WRITE | DELETE)
            .share_mode(0)
            .custom_flags(FLAG_OPEN_REPARSE_POINT)
            .open(&path)?;
        check_is_file(&file.metadata()?)?;
        // While `file` is open nobody can take its name, so this is the same file.
        let held = look(&path)?;
        drop(file);
        let found = tell(&held)?;
        if found.attributes & ATTRIBUTE_ENCRYPTED != 0 {
            // The keys that open it can't be given to the new one.
            return Err(in_the_way("a file that Windows encrypts"));
        }
        let security = security(&held).map_err(|error| not_kept(ACCESS, error))?;
        if let Some(security) = &security
            && security.can_be_audited()
        {
            return Err(may_be_audited(security));
        }
        Ok(Some(Old {
            found,
            security,
            held,
        }))
    }

    /// Creates a temporary file. One that is for the place of `old` has its access from the start.
    pub fn create(&self, name: &str, old: Option<&Old>) -> io::Result<(File, Made)> {
        let path = self.path.join(name);
        if let Some(old) = old {
            self.check_absence(&path, old)?;
        }
        let security = old.and_then(|old| old.security.as_ref());
        let attributes = old.map_or(0, |old| old.found.attributes & KEPT_ATTRIBUTES);
        let mut file = create_temporary(&path, security, attributes)?;
        let mut is_given = old.map_or(Ok(true), |old| give_list(&file, old));
        if let (Ok(false), Some(security)) = (&is_given, security) {
            // Windows left `WRITE_DAC` out of the handle, as it does where the list of the old one
            // denies it. So another file is created, which in addition lets the owner change the list,
            // until it gets the one of the old file. Windows only gives it an owner that who extracts
            // is or stands for.
            let done = discard(&file);
            #[cfg(test)]
            let done = tests::fail_if_asked("discard", done);
            // Not as Windows tells it, which would have other names tried and a file left by each.
            done.map_err(|error| not_kept(ACCESS, error))?;
            drop(file);
            let asked = security.letting_change_access();
            file = create_temporary(&path, asked.as_ref().or(Some(security)), attributes)?;
            is_given = old.map_or(Ok(true), |old| give_list(&file, old));
        }
        let made = is_given.and_then(|is_given| match old {
            Some(_) if !is_given => {
                let denied = io::Error::from_raw_os_error(ERROR_ACCESS_DENIED);
                Err(not_kept(ACCESS, denied))
            }
            Some(old) => prepare(&file, old),
            None => Ok(()),
        });
        match made.and_then(|()| file.try_clone()) {
            Ok(made) => Ok((file, Made(made))),
            Err(error) => {
                // It is empty, and there is nothing more to do about a file that can't be removed.
                let _ = discard(&file);
                Err(error)
            }
        }
    }

    /// Refuses an old file, which shows no list for audit entries, where that doesn't prove that it has none.
    /// A file beside `temporary` is made to find out. It is asked once, since DIR is held.
    fn check_absence(&self, temporary: &Path, old: &Old) -> io::Result<()> {
        if self.is_told.get() {
            return Ok(());
        }
        // Another name, since Windows can hold the one of a file that is gone for a while.
        let asked = temporary.with_extension("audit");
        let told = tells_of_hidden_entries(&asked);
        #[cfg(test)]
        let told = tests::tell_if_asked(told, &asked);
        let reason = match told {
            // As for the temporary file, another name is tried.
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => return Err(error),
            Err(error) if is_denied(&error) => {
                if !discard_denied(&asked) {
                    self.denials.set(self.denials.get() + 1);
                    if self.denials.get() < DENIED_TRIES {
                        return Err(error);
                    }
                    // A folder can deny each file that is to have a descriptor, which has a message of its own.
                    discard(&create_temporary(temporary, old.security.as_ref(), 0)?)?;
                }
                format!(" ({error})")
            }
            Err(error) => format!(" ({error})"),
            Ok(is_told) => {
                self.is_told.set(is_told);
                String::new()
            }
        };
        if self.is_told.get() || has_no_list(&self.path, &old.held) {
            self.is_told.set(true);
            return Ok(());
        }
        Err(io::Error::other(format!(
            "this folder doesn't tell whether the old one has audit entries{reason}, as a Samba server \
             and some other file systems don't, and a new file can't keep them, so the old one stays. Extract into another folder"
        )))
    }

    /// Gives the temporary file its name while it is still open. The inner error is of a file that
    /// has it already.
    pub fn commit(
        &self,
        file: File,
        temporary: &str,
        name: &str,
        old: Option<Old>,
    ) -> io::Result<io::Result<()>> {
        let path = self.path.join(name);
        let Some(old) = old else {
            return place_new(&file, &path).map(Ok);
        };
        copy_streams(&path, &self.path.join(temporary), &file, &old)?;
        let created = fs::FileTimes::new().set_created(old.held.metadata()?.created()?);
        file.set_times(created)
            .map_err(|error| not_kept("creation time", error))?;
        check_is_like(&file, &old)?;
        check_is_unchanged(&path, &old)?;
        place_over(&file, &path, old)
    }

    /// Removes a temporary file once every handle to it is closed.
    pub fn remove(&self, _: &str, made: &Made) -> io::Result<()> {
        discard(&made.0)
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

/// Removes a file whose creation was denied, and tells whether there was one. A Samba server denies the
/// integrity label only after it made the file, and leaves it. Windows can answer from what it remembers
/// of a network folder that there is none, so both calls are ones that can create a file, which the server
/// has to answer.
fn discard_denied(path: &Path) -> bool {
    let mut options = OpenOptions::new();
    options
        .write(true)
        .access_mode(DELETE)
        .share_mode(0)
        .custom_flags(FLAG_DELETE_ON_CLOSE | FLAG_OPEN_REPARSE_POINT);
    let made = options.clone().create_new(true).open(path);
    let was_left = made.is_err_and(|error| error.kind() == io::ErrorKind::AlreadyExists);
    if was_left {
        // It is empty, and there is nothing more to do about a file that can't be removed.
        let _ = options.create(true).open(path);
    }
    was_left
}

/// Whether the file system of a file has no lists, as FAT, exFAT or UDF. On a share the server would answer
/// for UDF, so it isn't asked there.
fn has_no_list(folder: &Path, file: &File) -> bool {
    let is_udf = || {
        let answer = is_on_udf(file);
        #[cfg(test)]
        let answer = answer || tests::UDF.get();
        answer
    };
    is_on_fat(file) || is_local(folder) && is_udf()
}

/// Whether a path without links is on a volume of this machine. Windows gives the one of a share as
/// `\\?\UNC\`, also when it has a letter, whatever its server says.
fn is_local(path: &Path) -> bool {
    let Some(Component::Prefix(prefix)) = path.components().next() else {
        return false;
    };
    match prefix.kind() {
        Prefix::VerbatimDisk(_) => true,
        // One without a letter.
        Prefix::Verbatim(name) => name.to_string_lossy().starts_with("Volume{"),
        _ => false,
    }
}

/// Whether this is the answer of Windows itself, and not a refusal of the tool.
pub fn is_denied(error: &io::Error) -> bool {
    error.raw_os_error() == Some(ERROR_ACCESS_DENIED)
}

/// The refusal where Windows denies each temporary file, when one is for the place of an old one. It is
/// the same for a folder that takes no new file and for one with an entry for OWNER RIGHTS that doesn't
/// let the owners of its files change their list. Windows takes no descriptor for a new file there,
/// whatever it says.
pub fn not_created(error: io::Error, is_for_old: bool) -> io::Error {
    if !is_for_old || !is_denied(&error) {
        return error;
    }
    let message = format!(
        "Windows denies a new file with the owner and the access list of the old one in this folder \
         ({error}), so the old one stays. Extract into another folder"
    );
    io::Error::new(error.kind(), message)
}

/// Creates a temporary file with the owner and the access of `security`, which isn't made where Windows
/// denies that. With what the folder gives, someone that the folder lets change lists could open it
/// before it gets the list of the old file.
fn create_temporary(path: &Path, security: Option<&Security>, attributes: u32) -> io::Result<File> {
    #[cfg(test)]
    tests::deny_if_asked()?;
    let created = create_new(path, security, attributes);
    #[cfg(test)]
    tests::note(&created);
    created.map_err(|error| match error.raw_os_error() {
        Some(ERROR_INVALID_OWNER) => not_kept("owner", error),
        Some(ERROR_PRIVILEGE_NOT_HELD) => not_kept(ACCESS, error),
        _ => error,
    })
}

/// Gives an empty file the access list of the old one as it is, with the marks of what came from the
/// folder. It was created with every entry of that list as its own. `false` when its handle isn't let
/// do that.
fn give_list(file: &File, old: &Old) -> io::Result<bool> {
    let Some(old) = &old.security else {
        return Ok(true);
    };
    let given = give_access(file, old);
    #[cfg(test)]
    let given = tests::fail_if_asked("list", given);
    match given {
        Err(error) if is_denied(&error) => Ok(false),
        // FAT can tell an access list and take none. What the file has is compared by `prepare`.
        Err(error) if !has_no_security(&error) => Err(not_kept(ACCESS, error)),
        _ => Ok(true),
    }
}

/// Gives an empty file what else the old one has and `create_new` doesn't give, and sees that it has
/// that and the owner and the access list.
fn prepare(file: &File, old: &Old) -> io::Result<()> {
    let (now, before) = (file.metadata()?.file_attributes(), old.found.attributes);
    // Windows doesn't take each of them when it creates a file.
    let missing = before & KEPT_ATTRIBUTES & !now;
    if missing != 0 {
        set_attributes(file, now | missing).map_err(|error| not_kept("attributes", error))?;
    }
    if (now ^ before) & ATTRIBUTE_COMPRESSED != 0 {
        let is_compressed = before & ATTRIBUTE_COMPRESSED != 0;
        compress(file, is_compressed).map_err(|error| not_kept("compression", error))?;
    }
    check_has_access_of(file, old.security.as_ref())?;
    check_attributes(file.metadata()?.file_attributes(), old.found.attributes)
}

/// Copies the named streams of the old file, as the one that says where a file was downloaded from.
/// `from` and `to` are the paths of the two files.
fn copy_streams(from: &Path, to: &Path, file: &File, old: &Old) -> io::Result<()> {
    let failed = |error| not_kept("named streams", error);
    let found = streams(&old.held).map_err(failed)?;
    for stream in &found {
        let [from, to] = [from, to].map(|path| {
            let mut path = path.as_os_str().to_owned();
            path.push(OsString::from_wide(&stream.name));
            PathBuf::from(path)
        });
        let mut from = File::open(from).map_err(failed)?;
        if identity(&from)? != old.found.identity {
            return Err(changed());
        }
        let mut options = OpenOptions::new();
        // Windows can refuse to open a hidden file to write by its path when this isn't said.
        options.attributes(old.found.attributes & KEPT_ATTRIBUTES);
        let to = options.write(true).create_new(true).open(to);
        io::copy(&mut from, &mut to.map_err(failed)?).map_err(failed)?;
    }
    if streams(&old.held).map_err(failed)? != found {
        return Err(changed());
    }
    if streams(file).map_err(failed)? != found {
        return Err(failed(another()));
    }
    Ok(())
}

/// Before it is put in place, fails if the new file doesn't have all that the old one had.
fn check_is_like(new: &File, old: &Old) -> io::Result<()> {
    check_has_access_of(new, old.security.as_ref())?;
    let (new, held) = (new.metadata()?, old.held.metadata()?);
    if new.creation_time() != held.creation_time() {
        return Err(not_kept("creation time", another()));
    }
    check_attributes(new.file_attributes(), old.found.attributes)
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

fn place_new(file: &File, path: &Path) -> io::Result<()> {
    rename(file, path, Over::Nothing).map_err(|error| {
        if error.kind() == io::ErrorKind::AlreadyExists {
            changed()
        } else {
            error
        }
    })
}

/// Puts a file in the place of the old one, in one step. The inner error is of a file that is there
/// already.
fn place_over(file: &File, path: &Path, old: Old) -> io::Result<io::Result<()>> {
    match rename(file, path, Over::Open) {
        // As on FAT and on a network share. There the old file can't be open, not even here.
        Err(error) if is_not_supported(&error) => place_over_closed(file, path, old).map(Ok),
        placed => placed.map(|()| check_last_moment(file, &old)),
    }
}

/// Puts a file in the place of the old one where that can't be open. Once it is closed nothing is known
/// about it any more, so what changes from here on is lost and not told. The last look is right before,
/// which leaves only the calls that close the old file and rename the new one.
fn place_over_closed(file: &File, path: &Path, old: Old) -> io::Result<()> {
    check_is_unchanged(path, &old)?;
    drop(old);
    rename(file, path, Over::Closed)
}

/// Between the last look at the old file and the exchange, someone could still change it. `file` is in
/// place, but nobody else can open it yet, so an access list that changed is given to it now. What
/// can't be given or can't be known any more is an error.
fn check_last_moment(file: &File, old: &Old) -> io::Result<()> {
    let (now, found) = (security(&old.held), tell(&old.held));
    #[cfg(test)]
    let now = tests::fail_if_asked("access", now);
    #[cfg(test)]
    let found = tests::fail_if_asked("content", found);
    let is_kept = match &now {
        Ok(now) if *now == old.security => true,
        Ok(Some(now)) => {
            // The audit entries that the old one got meanwhile can't be read, so they are lost.
            let given = give_access(file, now).and_then(|()| security(file));
            !now.can_be_audited()
                && given.is_ok_and(|given| given.is_some_and(|given| given.is_same_access(now)))
        }
        Ok(None) => false,
        // It is told below.
        Err(_) => true,
    };
    let problem = match (is_kept, now, found) {
        (false, ..) => {
            "the owner, the access list or the audit entries of the old one changed right \
                        before, and the new one doesn't have that"
                .to_owned()
        }
        (_, Err(error), _) | (_, _, Err(error)) => {
            format!("Windows doesn't tell whether the old one changed right before ({error})")
        }
        (_, _, Ok(now)) if (now.size, now.written) != (old.found.size, old.found.written) => {
            "the content of the old one changed right before, and the new one doesn't have that"
                .to_owned()
        }
        _ => return Ok(()),
    };
    let message = format!("the new file is in place, but {problem}");
    Err(io::Error::other(message))
}

/// Fails if a file doesn't have the owner and the access list of the old one, as they are.
fn check_has_access_of(new: &File, old: Option<&Security>) -> io::Result<()> {
    let new = security(new).map_err(|error| not_kept(ACCESS, error))?;
    let what = match (&new, old) {
        (None, None) => return Ok(()),
        (Some(new), Some(old)) if new.is_same_access(old) => return Ok(()),
        (Some(new), Some(old)) if !new.has_owner_of(old) => "owner",
        _ => ACCESS,
    };
    // The log of the tests has to tell what Windows did, and what `println` writes is only shown for a
    // test that fails.
    #[cfg(test)]
    {
        use std::io::Write;
        let _ = writeln!(io::stderr(), "WINDOWS GAVE {new:?}\n         FOR {old:?}");
    }
    Err(not_kept(what, another()))
}

/// The folder can give a file more attributes, but none of the old ones may be missing. It can't be
/// encrypted or compressed when the old one isn't, though.
fn check_attributes(new: u32, old: u32) -> io::Result<()> {
    for (attribute, what) in [
        (ATTRIBUTE_ENCRYPTED, "encryption"),
        (ATTRIBUTE_COMPRESSED, "compression"),
    ] {
        if (new ^ old) & attribute != 0 {
            return Err(not_kept(what, another()));
        }
    }
    for (attribute, what) in [
        (0x2, "hidden attribute"),
        (0x4, "system attribute"),
        (0x2000, "not content indexed attribute"),
    ] {
        if old & attribute & !new != 0 {
            return Err(not_kept(what, another()));
        }
    }
    Ok(())
}

fn another() -> io::Error {
    io::Error::other("Windows gave it another")
}

/// The refusal of a file whose list can have audit entries. One that looks empty has entries that
/// aren't shown, but for one without any that ReFS can keep, and nothing tells of audit entries beside
/// a label.
fn may_be_audited(security: &Security) -> io::Error {
    io::Error::other(if security.has_labels() {
        "the old one has an integrity label, a resource attribute or a central policy, and then \
         Windows doesn't tell without a privilege whether it has audit entries too, which a new file \
         can't keep, so the old one stays"
    } else {
        "the old one has a SACL whose entries Windows doesn't show without a privilege, such as audit \
         entries, an access filter or a process trust label, and a new file can't keep them, so the \
         old one stays"
    })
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

/// Opens what is at a path, even if it is a link, only to ask about it. That gets in the way of
/// nobody, and nobody can keep it from happening by having the file open.
fn look(path: &Path) -> io::Result<File> {
    OpenOptions::new()
        .access_mode(READ_CONTROL | READ_ATTRIBUTES)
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

/// These only run on Windows. They check what the module says that the handles and the renaming do,
/// which the documentation alone doesn't prove.
#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::io::Write;
    use std::os::windows::fs::{FileTimesExt, symlink_file};
    use std::process::{Command, Stdio};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::{Duration, SystemTime};

    use win_security::accounts::{self, Account};

    use super::*;
    use crate::publish::{DENIED_TRIES, Folder as Output, temporary_name};

    fn assert_not_created(message: &str) {
        let start = "Windows denies a new file with the owner and the access list of the old one";
        let end = "so the old one stays. Extract into another folder";
        assert!(
            message.starts_with(start) && message.ends_with(end),
            "{message}"
        );
    }

    thread_local! {
        /// What each temporary file of this test was created with.
        static CREATED: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
        /// How many of the next temporary files are denied.
        static DENIALS: Cell<u32> = const { Cell::new(0) };
        /// What is told in this test about whether a hidden list shows, and how often it was asked.
        static TOLD: Cell<Option<Result<bool, i32>>> = const { Cell::new(None) };
        static ASKED: Cell<u32> = const { Cell::new(0) };
        /// Whether the file that asks is there although its creation was denied.
        static LEFT: Cell<bool> = const { Cell::new(false) };
        /// Whether the file system answers as UDF.
        pub(super) static UDF: Cell<bool> = const { Cell::new(false) };
        /// Whether only the next question gets that answer.
        static ONCE: Cell<bool> = const { Cell::new(false) };
        /// The call that is to fail once in this test, and with which error.
        static FAILURE: Cell<Option<(&'static str, i32)>> = const { Cell::new(None) };
    }

    /// Keeps what a temporary file has before it is given anything.
    pub(super) fn note(created: &io::Result<File>) {
        if let Ok(file) = created {
            let told = format!("{:?}", security(file).unwrap());
            CREATED.with_borrow_mut(|all| all.push(told));
        }
    }

    /// Puts the error that a test asks for in place of what a call gave.
    pub(super) fn fail_if_asked<T>(call: &str, done: io::Result<T>) -> io::Result<T> {
        match FAILURE.get() {
            Some((asked, code)) if asked == call => {
                FAILURE.set(None);
                Err(io::Error::from_raw_os_error(code))
            }
            _ => done,
        }
    }

    /// Counts the question, and answers as the server that a test asks for.
    pub(super) fn tell_if_asked(told: io::Result<bool>, path: &Path) -> io::Result<bool> {
        ASKED.set(ASKED.get() + 1);
        if LEFT.get() {
            fs::write(path, "").unwrap();
        }
        let asked_for = if ONCE.get() { TOLD.take() } else { TOLD.get() };
        match asked_for {
            Some(told) => told.map_err(io::Error::from_raw_os_error),
            None => told,
        }
    }

    /// Denies a creation as Windows does, while a test asks for that.
    pub(super) fn deny_if_asked() -> io::Result<()> {
        let left = DENIALS.get();
        DENIALS.set(left.saturating_sub(1));
        match left {
            0 => Ok(()),
            _ => Err(io::Error::from_raw_os_error(ERROR_ACCESS_DENIED)),
        }
    }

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

    /// An audit entry of a file itself, for who writes to it.
    const OWN_AUDIT: &str = "S:(AU;SAFA;WD;;;BU)";
    /// An audit entry that a folder gives to each file made in it.
    const FOLDER_AUDIT: &str = "S:(AU;OICISAFA;FA;;;WD)";

    /// Gives a file or a folder these audit entries, which takes an administrator. .NET turns the
    /// privilege on for it.
    fn audit(kind: &str, path: &Path, entries: &str) {
        let class = if kind == "File" { "File" } else { "Directory" };
        dotnet(&format!(
            "$ErrorActionPreference = 'Stop'; \
             $new = New-Object Security.AccessControl.{class}Security; \
             $new.SetSecurityDescriptorSddlForm('{entries}', 'Audit'); \
             [IO.{class}]::SetAccessControl('{}', $new)",
            path.display()
        ));
    }

    /// The audit entries of a file, which the code under test never sees.
    fn audited(path: &Path) -> String {
        dotnet(&format!(
            "$ErrorActionPreference = 'Stop'; \
             [IO.File]::GetAccessControl('{}', 'Audit').GetSecurityDescriptorSddlForm('Audit')",
            path.display()
        ))
    }

    /// The access list as icacls saves it. What .NET tells isn't always just what the file holds, as
    /// about whether a list is protected that has no entry of the folder and no mark.
    fn saved_sddl(path: &Path) -> String {
        let saved = std::env::temp_dir().join(format!("saved-{}.acl", std::process::id()));
        icacls(path, &["/save", saved.to_str().unwrap()], &[]);
        let bytes = fs::read(&saved).unwrap();
        fs::remove_file(&saved).unwrap();
        let (units, _) = bytes.as_chunks();
        let units: Vec<_> = units.iter().map(|unit| u16::from_le_bytes(*unit)).collect();
        // The first line is the name of the file.
        let text = String::from_utf16_lossy(&units);
        text.lines().nth(1).unwrap_or_default().to_owned()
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
        // A file that someone has open and lets nobody delete can't be replaced.
        let mut held = None;
        let done = scratch.publish_with("old", |mut file| {
            let mut options = OpenOptions::new();
            options.read(true).share_mode(SHARE_READ_AND_WRITE);
            held = Some(options.open(&old)?);
            file.write_all(b"new")
        });
        assert!(done.is_err(), "a file that can't be deleted was replaced");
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

    /// The rest of the module looks at the destination before the renaming, which has its own way to
    /// open it.
    #[test]
    fn a_link_or_a_folder_that_comes_at_the_last_moment_is_not_followed() {
        let scratch = Scratch::new("last");
        let outside = scratch.root.join("outside");
        fs::write(&outside, "outside").unwrap();

        let new = scratch.out.join("new");
        let folder = super::Folder::open(&scratch.out, &Cell::new(0)).unwrap();
        let (file, made) = folder.create("temporary", None).unwrap();
        link(&new, &outside);
        assert_eq!(error(place_new(&file, &new)), changed().to_string());
        folder.remove("temporary", &made).unwrap();
        drop((file, made, folder));
        fs::remove_file(&new).unwrap();

        let old = scratch.old("old");
        let ready = Ready::new(&scratch);
        fs::rename(&old, scratch.root.join("aside")).unwrap();
        link(&old, &outside);
        ready.place().unwrap().unwrap();
        assert!(!fs::symlink_metadata(&old).unwrap().is_symlink());
        assert_eq!(text_of(&old), "new");
        assert_eq!(text_of(&outside), "outside");

        let ready = Ready::new(&scratch);
        fs::remove_file(&old).unwrap();
        fs::create_dir(&old).unwrap();
        let done = ready.place();
        assert!(done.is_err() && old.is_dir(), "a folder was replaced");
        assert_eq!(names(&scratch.out), ["old"]);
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
        fs::write(stream("empty"), "").unwrap();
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
        let kept = KEPT_ATTRIBUTES | ATTRIBUTE_COMPRESSED;
        let got = found.file_attributes();
        assert_eq!(got & kept, kept, "the attributes are {got:#x}");
        assert_eq!(text_of(&stream("Zone.Identifier")), zone);
        assert_eq!(text_of(&stream("note")), "kept");
        assert_eq!(text_of(&stream("empty")), "");
        assert_eq!(run("icacls", &[old.as_os_str()]), access, "access list");
        assert_eq!(names(&scratch.out), ["old"]);
    }

    #[test]
    fn a_replaced_file_keeps_its_owner_and_access_list() {
        let scratch = Scratch::new("access");
        let own = own_name();
        let grant = format!("{own}:F");
        let cases: [(&str, &[&str]); 7] = [
            ("all of the folder", &[]),
            ("one more", &["/grant", "*S-1-1-0:(R)"]),
            ("one denied", &["/deny", "*S-1-5-7:(R)"]),
            (
                "nothing of the folder",
                &["/inheritance:r", "/grant:r", &grant],
            ),
            ("copied from the folder", &["/inheritance:d"]),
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
            // The temporary file has the same from its first byte on.
            let (count, given, told) = while_written.unwrap();
            let (after, got) = (sddl(&old), security_at(&old));
            let is_right = done.is_ok()
                && text_of(&old) == "new"
                && (&after, &got) == (&before, &held)
                && count == 1
                && (&told, &given) == (&before, &held);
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

    /// Leaves a file only to administrators and to SYSTEM, with a list of the old kind. It isn't
    /// protected from what the folder gives and has no mark that says how it was made, as the ones
    /// that a program gives a file when it creates it.
    fn restrict_without_marks(path: &Path) {
        let mut list = vec![2, 0, 52, 0, 2, 0, 0, 0];
        // Each entry allows everything to one SID.
        list.extend([0, 0, 24, 0, 0xFF, 0x01, 0x1F, 0]);
        list.extend([1, 2, 0, 0, 0, 0, 0, 5, 32, 0, 0, 0, 0x20, 2, 0, 0]);
        list.extend([0, 0, 20, 0, 0xFF, 0x01, 0x1F, 0]);
        list.extend([1, 1, 0, 0, 0, 0, 0, 5, 18, 0, 0, 0]);
        let content = fs::read(path).unwrap();
        fs::remove_file(path).unwrap();
        let security = descriptor_with(&list);
        let mut file = create_new(path, Some(&security), 0).unwrap();
        give_access(&file, &security).unwrap();
        file.write_all(&content).unwrap();
        drop(file);
        let (told, held) = (saved_sddl(path), security_at(path));
        assert_eq!(told, "D:(A;;FA;;;BA)(A;;FA;;;SY)", "{held:?}");
        let expected = "access [(0 0 1f01ff S-1-5-32-544)(0 0 1f01ff S-1-5-18)]";
        assert!(format!("{held:?}").ends_with(expected), "{held:?}");
    }

    #[test]
    fn an_access_list_that_denies_changing_it_is_kept() {
        let scratch = Scratch::new("denied");
        // Without an entry for OWNER RIGHTS, the owner of a file can change its list whatever it
        // denies.
        icacls(&scratch.out, &["/grant"], &["*S-1-3-4:(OI)(CI)F"]);
        let deny = |path: &Path, rights: &str| {
            icacls(path, &["/deny"], &[&format!("*S-1-1-0:{rights}")]);
        };
        // Of the file itself, and of one that takes nothing from its folder.
        let own = scratch.old("own");
        deny(&own, "(WDAC)");
        let protected = scratch.old("protected");
        icacls(&protected, &["/inheritance:d"], &[]);
        deny(&protected, "(WDAC)");
        for path in [&own, &protected] {
            let name = path.file_name().unwrap().to_str().unwrap();
            let before = security_at(path);
            CREATED.take();
            scratch.publish(name, "new").unwrap();
            assert_eq!(security_at(path), before, "{name}");
            assert_eq!(text_of(path), "new");
            // The second file lets who extracts change the list and is otherwise like the first.
            let [first, second] = &CREATED.take()[..] else {
                panic!("{name} wasn't created twice");
            };
            let own = first.strip_prefix("Some(owner ").unwrap();
            let own = own.split(',').next().unwrap();
            let list = format!("access [(0 0 40000 {own})");
            assert_eq!(*second, first.replacen("access [", &list, 1), "{name}");
        }
        // A first file that can't be removed ends it, since each other name would leave one more.
        FAILURE.set(Some(("discard", ERROR_ACCESS_DENIED)));
        let message = error(scratch.publish("own", "newer"));
        assert!(message.contains(ACCESS), "{message}");
        assert_eq!((CREATED.take().len(), text_of(&own)), (1, "new".into()));
        assert_eq!(names(&scratch.out), ["own", "protected"]);
    }

    /// The folder takes no file with a descriptor, and one without it isn't made, also where it would
    /// have the list of the old one.
    #[test]
    fn a_file_in_a_folder_that_keeps_owners_from_changing_lists_is_refused() {
        let scratch = Scratch::new("owners");
        let other = scratch.old("other");
        restrict(&other);
        icacls(&scratch.out, &["/grant"], &["*S-1-3-4:(OI)(CI)M"]);
        icacls(&scratch.out, &["/deny"], &["*S-1-1-0:(OI)(CI)(WDAC)"]);
        scratch.publish("inherited", "old").unwrap();
        let inherited = scratch.out.join("inherited");
        let before = [&inherited, &other].map(|path| security_at(path));
        CREATED.take();
        for name in ["inherited", "other"] {
            let message = error(scratch.publish(name, "new"));
            assert_not_created(&message);
        }
        assert_eq!(CREATED.take(), [""; 0]);
        assert_eq!([&inherited, &other].map(|path| security_at(path)), before);
        assert_eq!([text_of(&inherited), text_of(&other)], ["old", "old"]);
        assert_eq!(names(&scratch.out), ["inherited", "other"]);
    }

    #[test]
    fn every_file_for_the_place_of_an_old_one_has_its_list_from_its_creation() {
        let scratch = Scratch::new("born");
        scratch.old("of the folder");
        restrict(&scratch.old("its own"));
        for name in ["of the folder", "its own"] {
            let old = scratch.out.join(name);
            let before = security_at(&old);
            // The same entries, and nothing of the folder.
            let born = create_new(&scratch.out.join("born"), Some(&before), 0).unwrap();
            let entries = format!("{:?}", security(&born).unwrap());
            discard(&born).unwrap();
            drop(born);
            // Two denials are as for a name whose file was just being removed.
            for denied in [0, DENIED_TRIES - 1] {
                CREATED.take();
                DENIALS.set(denied);
                scratch.publish(name, "new").unwrap();
                assert_eq!(CREATED.take(), [entries.as_str()], "{name}");
                assert_eq!(
                    (text_of(&old), security_at(&old)),
                    ("new".into(), before.clone())
                );
            }
            DENIALS.set(DENIED_TRIES);
            let message = error(scratch.publish(name, "newer"));
            assert_not_created(&message);
            assert_eq!((DENIALS.get(), CREATED.take()), (0, Vec::new()), "{name}");
            assert_eq!((text_of(&old), security_at(&old)), ("new".into(), before));
        }
        assert_eq!(names(&scratch.out), ["its own", "of the folder"]);
    }

    #[test]
    fn a_name_of_a_removed_file_that_is_still_open_is_passed_over() {
        let scratch = Scratch::new("pending");
        let folder = Folder::lock(fs::canonicalize(&scratch.out).unwrap(), &Cell::new(0)).unwrap();
        // Two files that are removed once they are closed, by the older of the two ways.
        let next = Cell::new(7);
        let pending = [7, 8].map(|number| {
            let path = scratch.out.join(temporary_name(number, "part"));
            let file = create_new(&path, None, 0).unwrap();
            discard(&file).unwrap();
            (path, file)
        });
        for (path, _) in &pending {
            assert!(is_denied(&create_new(path, None, 0).unwrap_err()));
        }
        let create = |name: &str| folder.create(name, None);
        let (name, made) = create_free(&next, "part", create).unwrap();
        assert_eq!(name, temporary_name(9, "part"));
        drop((made, pending));

        // The answer of a folder that takes no file comes after a few names.
        let tried = Cell::new(0);
        let done = create_free::<()>(&next, "part", |_| {
            tried.set(tried.get() + 1);
            Err(io::Error::from_raw_os_error(ERROR_ACCESS_DENIED))
        });
        assert!(is_denied(&done.unwrap_err()));
        assert_eq!(tried.get(), DENIED_TRIES);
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

    /// Whoever replaces the file can't read its audit entries, and a new one only gets the ones of the
    /// folder. This needs an administrator, to give them and to read them back.
    #[test]
    fn a_file_that_can_be_audited_stays_with_its_audit_entries() {
        if !accounts::are_allowed() {
            return;
        }
        let scratch = Scratch::shared("audit");
        let user = account("audit");
        let grant = format!("{}:(OI)(CI)M", user.name());
        icacls(&scratch.out, &["/grant"], &[&grant]);
        let low = |path: &Path| icacls(path, &["/setintegritylevel", "Low"], &[]);
        let plain = scratch.root.join("plain");
        fs::write(&plain, "old").unwrap();
        // The folder gives nothing yet, so this one has only its own.
        let own = scratch.old("own");
        audit("File", &own, OWN_AUDIT);
        audit("Folder", &scratch.out, FOLDER_AUDIT);
        scratch.old("of the folder");
        low(&scratch.old("with a label"));
        let both = scratch.old("own with a label");
        audit("File", &both, OWN_AUDIT);
        low(&both);
        let mut failures = Vec::new();
        let olds = ["own", "of the folder", "with a label", "own with a label"];
        for name in olds {
            let old = scratch.out.join(name);
            let before = (audited(&old), sddl(&old));
            assert!(before.0.contains("(AU;"), "{name}: {before:?}");
            let done = scratch.publish(name, "new");
            let after = (audited(&old), sddl(&old));
            let expected = if name.ends_with("label") {
                "the old one has an integrity label, a resource attribute or a central policy"
            } else {
                "the old one has a SACL whose entries Windows doesn't show without a privilege"
            };
            let is_told = matches!(&done, Err(error) if error.to_string().starts_with(expected));
            if !is_told || after != before || text_of(&old) != "old" {
                failures.push(format!("{name}: {done:?}\n  {before:?}\n  {after:?}"));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));

        // An account without the privilege is refused in the same way, also for a file of its own.
        let done = user.run(|| {
            fs::write(scratch.out.join("user"), "old")?;
            scratch.publish("user", "new")
        });
        let message = error(done.unwrap());
        assert!(message.contains("such as audit entries"), "{message}");
        assert_eq!(text_of(&scratch.out.join("user")), "old");

        // A file that has none is replaced, and gets the ones of the folder, as a new one does.
        let moved = scratch.out.join("without");
        fs::rename(&plain, &moved).unwrap();
        assert_eq!(audited(&moved), "");
        for name in ["without", "new"] {
            scratch.publish(name, "new").unwrap();
            let path = scratch.out.join(name);
            assert!(audited(&path).contains("(AU;ID"), "{name}");
            assert_eq!(text_of(&path), "new");
        }
        let left = names(&scratch.out);
        assert_eq!(left.len(), olds.len() + 3, "{left:?}");
    }

    #[test]
    fn the_path_of_a_share_is_not_local() {
        assert!(is_local(Path::new(r"\\?\C:\out")));
        let volume = r"\\?\Volume{7e7c2b2a-0000-0000-0000-100000000000}\out";
        assert!(is_local(Path::new(volume)));
        for path in [
            r"\\?\UNC\server\share",
            r"\\?\UNC\C:\share",
            r"\\server\share",
            r"out",
        ] {
            assert!(!is_local(Path::new(path)), "{path}");
        }
    }

    #[test]
    fn udf_is_only_believed_on_a_volume_of_this_machine() {
        let scratch = Scratch::new("udf");
        let file = File::open(scratch.old("name")).unwrap();
        let (local, share) = (Path::new(r"\\?\C:\out"), Path::new(r"\\?\UNC\server\share"));
        assert!(!has_no_list(local, &file));
        UDF.set(true);
        assert!(has_no_list(local, &file));
        assert!(!has_no_list(share, &file));
        drop(file);
        TOLD.set(Some(Ok(false)));
        scratch.publish("name", "new").unwrap();
        assert_eq!(text_of(&scratch.out.join("name")), "new");
    }

    /// As on a Samba server, which shows no list whatever the file has.
    #[test]
    fn a_file_is_not_replaced_where_a_hidden_list_would_not_show() {
        let scratch = Scratch::new("untold");
        let path = scratch.old("name");
        let denied = Err(ERROR_ACCESS_DENIED);
        for (told, reason, is_left) in [
            (Ok(false), "", false),
            (Err(1314), " (", false),
            (denied, " (", true),
            (denied, " (", false),
        ] {
            TOLD.set(Some(told));
            LEFT.set(is_left);
            let message = error(scratch.publish("name", "new"));
            let start = "this folder doesn't tell whether the old one has audit entries";
            assert!(
                message.starts_with(&format!("{start}{reason}")),
                "{message}"
            );
            assert!(
                message.ends_with("so the old one stays. Extract into another folder"),
                "{message}"
            );
            assert_eq!(text_of(&path), "old");
            // A new file has nothing to keep.
            scratch.publish("new", "new").unwrap();
            assert_eq!(names(&scratch.out), ["name", "new"]);
            fs::remove_file(scratch.out.join("new")).unwrap();
        }
        // It is denied as the temporary file is, by a folder that takes no descriptor.
        TOLD.set(Some(denied));
        DENIALS.set(1);
        assert_not_created(&error(scratch.publish("name", "new")));
        assert_eq!(names(&scratch.out), ["name"]);
        // Nor is a file without a descriptor, which a server can say of each.
        TOLD.set(Some(Ok(false)));
        let output = Output::open(&scratch.out).unwrap();
        let input = &scratch.input;
        let mut old = output.system.existing("name", input).unwrap().unwrap();
        old.security = None;
        let message = error(output.system.create("part", Some(&old)).map(drop));
        assert!(message.starts_with("this folder doesn't tell"), "{message}");
        drop((old, output));
        assert_eq!(names(&scratch.out), ["name"]);
        // A name that is taken or denied for a while is no answer.
        for code in [80, ERROR_ACCESS_DENIED] {
            TOLD.set(Some(Err(code)));
            ONCE.set(true);
            scratch.publish("name", "new").unwrap();
            assert_eq!(text_of(&path), "new");
            assert_eq!(names(&scratch.out), ["name"]);
        }
        ONCE.set(false);
        // Windows itself tells, and is asked once for a folder.
        TOLD.set(None);
        ASKED.set(0);
        let output = Output::open(&scratch.out).unwrap();
        for name in ["name", "other", "last"] {
            scratch.old(name);
            let fill = |mut file: &File| file.write_all(b"new");
            output
                .publish(name, &scratch.input, |error| error, fill)
                .unwrap();
            assert_eq!(text_of(&scratch.out.join(name)), "new");
        }
        assert_eq!(ASKED.get(), 1);
        drop(output);
        assert_eq!(names(&scratch.out), ["last", "name", "other"]);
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
        let changes: [&[&str]; 4] = [
            &["/grant", "*S-1-1-0:(R)"],
            &["/inheritance:d"],
            &["/setowner", "*S-1-5-18"],
            &["audit"],
        ];
        let mut failures = Vec::new();
        for change in changes {
            let old = scratch.old("old");
            icacls(&old, &["/setowner", &own], &[]);
            let done = scratch.publish_with("old", |mut file| {
                if change == ["audit"] {
                    audit("File", &old, OWN_AUDIT);
                } else {
                    icacls(&old, change, &[]);
                }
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

    /// A new file that is complete, right before it is put in place, after the last look at the old
    /// one.
    struct Ready {
        folder: super::Folder,
        old: Old,
        file: File,
        made: Made,
    }

    impl Ready {
        fn new(scratch: &Scratch) -> Self {
            let folder = super::Folder::open(&scratch.out, &Cell::new(0)).unwrap();
            let old = folder.existing("old", &scratch.input).unwrap().unwrap();
            let (mut file, made) = folder.create("temporary", Some(&old)).unwrap();
            file.write_all(b"new").unwrap();
            Self {
                folder,
                old,
                file,
                made,
            }
        }

        fn place(self) -> io::Result<io::Result<()>> {
            self.place_by(place_over)
        }

        fn place_by<T>(self, place: fn(&File, &Path, Old) -> io::Result<T>) -> io::Result<T> {
            let path = self.folder.path.join("old");
            let placed = place(&self.file, &path, self.old);
            if placed.is_err() {
                self.folder.remove("temporary", &self.made).unwrap();
            }
            placed
        }
    }

    #[test]
    fn an_access_list_that_changes_at_the_last_moment_is_the_one_that_stays() {
        let scratch = Scratch::new("late-access");
        let old = scratch.old("old");
        let mut failures = Vec::new();
        let changes: [&[&str]; 2] = [&["/grant", "*S-1-1-0:(R)"], &["/inheritance:d"]];
        for change in changes {
            let ready = Ready::new(&scratch);
            icacls(&old, change, &[]);
            let (before, held) = (sddl(&old), security_at(&old));
            let done = ready.place();
            let after = sddl(&old);
            let is_same = after == before && security_at(&old) == held;
            if !matches!(done, Ok(Ok(()))) || !is_same || text_of(&old) != "new" {
                failures.push(format!("{change:?}: {done:?}\n  {before}\n  {after}"));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
        assert_eq!(names(&scratch.out), ["old"]);
    }

    #[test]
    fn a_change_at_the_last_moment_that_is_lost_is_told() {
        let scratch = Scratch::new("late-lost");
        let security = "owner, the access list or the audit entries";
        for (change, what) in [
            ("owner", security),
            ("audit entries", security),
            ("label", security),
            ("content", "content"),
        ] {
            let old = scratch.old("old");
            let ready = Ready::new(&scratch);
            match change {
                "owner" => icacls(&old, &["/setowner", "*S-1-5-18"], &[]),
                "audit entries" => audit("File", &old, OWN_AUDIT),
                "label" => icacls(&old, &["/setintegritylevel", "Low"], &[]),
                _ => {
                    let mut file = OpenOptions::new().append(true).open(&old).unwrap();
                    file.write_all(b", and more").unwrap();
                }
            }
            let message = error(ready.place().unwrap());
            let expected = format!("the new file is in place, but the {what} of the old one");
            assert!(message.starts_with(&expected), "{message}");
            assert_eq!(text_of(&old), "new", "{message}");
            fs::remove_file(&old).unwrap();
        }
    }

    /// Where a file that is open can't be replaced, nothing can be given or told after the exchange.
    #[test]
    fn a_change_before_the_old_file_is_closed_leaves_it() {
        let scratch = Scratch::new("late-closed");
        let changes = ["owner", "access list", "audit entries", "label", "content"];
        for change in changes {
            let old = scratch.old("old");
            let ready = Ready::new(&scratch);
            match change {
                "owner" => icacls(&old, &["/setowner", "*S-1-5-18"], &[]),
                "access list" => icacls(&old, &["/grant", "*S-1-1-0:(R)"], &[]),
                "audit entries" => audit("File", &old, OWN_AUDIT),
                "label" => icacls(&old, &["/setintegritylevel", "Low"], &[]),
                _ => fs::write(&old, "newer work").unwrap(),
            }
            let (before, held) = (text_of(&old), security_at(&old));
            let message = error(ready.place_by(place_over_closed));
            assert_eq!(message, changed().to_string(), "{change}");
            assert_eq!(text_of(&old), before, "{change}");
            assert!(security_at(&old) == held, "{change}");
            assert_eq!(names(&scratch.out), ["old"], "{change}");
            fs::remove_file(&old).unwrap();
        }
        let old = scratch.old("old");
        Ready::new(&scratch).place_by(place_over_closed).unwrap();
        assert_eq!(text_of(&old), "new");
        assert_eq!(names(&scratch.out), ["old"]);
    }

    /// The new file may then have an access list that the old one no longer had.
    #[test]
    fn an_old_file_that_can_not_be_looked_at_after_the_exchange_is_told() {
        let scratch = Scratch::new("late-unknown");
        // An archive with one empty file.
        let mut archive = b"DPMX".to_vec();
        archive.extend([48_u32, 1, 0].map(u32::to_le_bytes).as_flattened());
        archive.extend(b"old");
        archive.resize(48, 0);
        fs::write(&scratch.input, archive).unwrap();
        for call in ["access", "content"] {
            let old = scratch.old("old");
            FAILURE.set(Some((call, 5)));
            let message = error(scratch.publish("old", "new"));
            let expected =
                "the new file is in place, but Windows doesn't tell whether the old one changed";
            assert!(message.starts_with(expected), "{call}: {message}");
            assert_eq!(text_of(&old), "new", "{call}");

            // The whole program ends with 2 then, and with 0 when nothing fails.
            let command = crate::cli::Command {
                file: scratch.input.clone(),
                archive: None,
                action: crate::cli::Action::Extract {
                    folder: scratch.out.clone(),
                    names: None,
                },
            };
            for code in [2, 0] {
                fs::write(&old, "old").unwrap();
                FAILURE.set((code == 2).then_some((call, 5)));
                assert_eq!(crate::run(&command), code.into(), "{call}");
                assert_eq!(FAILURE.get(), None, "{call} wasn't reached");
                assert_eq!(text_of(&old), "", "{call}");
            }
        }
        assert_eq!(names(&scratch.out), ["old"]);
    }

    #[test]
    fn a_file_system_that_takes_no_access_list_is_decided_by_what_the_file_has() {
        let scratch = Scratch::new("no-list");
        let old = scratch.old("old");
        // A second file is tried where the handle of the first one isn't let give the list.
        for (code, is_replaced) in [(1, true), (50, true), (5, true), (87, false)] {
            fs::write(&old, "old").unwrap();
            FAILURE.set(Some(("list", code)));
            let done = scratch.publish("old", "new");
            assert_eq!(done.is_ok(), is_replaced, "{code}: {done:?}");
            let expected = if is_replaced { "new" } else { "old" };
            assert_eq!(text_of(&old), expected, "{code}");
        }
        // When the list wasn't given, the file has every entry as its own, and that is refused.
        let folder = super::Folder::open(&scratch.out, &Cell::new(0)).unwrap();
        let held = folder.existing("old", &scratch.input).unwrap().unwrap();
        let path = scratch.out.join("other");
        let other = create_new(&path, held.security.as_ref(), 0).unwrap();
        let message = error(check_has_access_of(&other, held.security.as_ref()));
        assert!(message.contains("can't keep the access list"), "{message}");
    }

    #[test]
    fn a_temporary_file_can_not_be_taken_while_it_is_written() {
        let scratch = Scratch::new("taken");
        scratch.old("old");
        for name in ["old", "new"] {
            let mut tried = Vec::new();
            let done = scratch.publish_with(name, |mut file| {
                let path = &temporary_files(&scratch.out)[0];
                let moved = fs::rename(path, scratch.root.join("aside"));
                for done in [moved, fs::remove_file(path), fs::read(path).map(drop)] {
                    tried.push(done.map_err(|error| error.raw_os_error()));
                }
                file.write_all(b"new")
            });
            done.unwrap();
            // 32 is ERROR_SHARING_VIOLATION.
            assert_eq!(tried, [Err(Some(32)); 3], "{name}");
            assert_eq!(text_of(&scratch.out.join(name)), "new");
        }
        assert_eq!(names(&scratch.out), ["new", "old"]);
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
            (0x820, 0x820, true),
            (0x820, 0x20, false),
            (0x20, 0x820, false),
            (0x4020, 0x20, false),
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
        let is_audit = |kind: Option<&std::ffi::OsStr>| kind.is_some_and(|kind| kind == "audit");
        let (done, (watched, is_empty)) = std::thread::scope(|scope| {
            let watch = scope.spawn(|| {
                let mut seen = std::collections::BTreeMap::new();
                let mut is_empty = true;
                while !is_done.load(Ordering::Relaxed) {
                    for name in fs::read_dir(&scratch.out).into_iter().flatten().flatten() {
                        let path = name.path();
                        if path != open && !path.extension().is_some_and(|kind| kind == "lock") {
                            let kind = path.extension().map(|kind| kind.to_owned());
                            if is_audit(kind.as_deref()) {
                                is_empty &=
                                    fs::metadata(&path).map_or(true, |found| found.len() == 0);
                            }
                            *seen.entry((kind, try_to_read(&reader, &path))).or_insert(0) += 1;
                        }
                    }
                }
                (seen, is_empty)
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
        // open, would say that only that kept the account out. That is so for the file that asks about
        // audit entries, which has the access of the folder and never any content.
        let is_expected = |kind: Option<&std::ffi::OsStr>, code: &Result<(), _>| {
            [Err(Some(5)), Err(Some(2))].contains(code) || is_audit(kind) && *code == Err(Some(32))
        };
        assert!(
            watched
                .keys()
                .all(|(kind, code)| is_expected(kind.as_deref(), code)),
            "{watched:?}"
        );
        assert!(
            is_empty,
            "the file that asks about audit entries has content"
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

    /// The temporary file has the access list that the old one had when it was created, so once the
    /// old one is more restricted it may not be there when it is closed.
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

    /// `ReplaceFileW` would add the entries of the folder to such a list, which let the account in.
    #[test]
    fn another_account_never_opens_a_restricted_file_that_the_folder_would_open() {
        const ROUNDS: usize = 60;
        if !accounts::are_allowed() {
            return;
        }
        let scratch = Scratch::shared("unmarked");
        let reader = account("unmarked");
        let (restricted, open) = (scratch.old("restricted"), scratch.old("open"));
        restrict_without_marks(&restricted);
        let (before, told) = (security_at(&restricted), saved_sddl(&restricted));
        assert_eq!(try_to_read(&reader, &open), Ok(()), "the open file");
        assert_eq!(try_to_read(&reader, &restricted), Err(Some(5)));

        let is_done = AtomicBool::new(false);
        let (failures, watched) = std::thread::scope(|scope| {
            // One thread only tries the name that is replaced, so it falls on the exchange often.
            let watch = |finds_all: bool| {
                let (is_done, scratch, reader) = (&is_done, &scratch, &reader);
                let restricted = &restricted;
                move || {
                    let mut seen = std::collections::BTreeMap::new();
                    while !is_done.load(Ordering::Relaxed) {
                        let mut paths = vec![restricted.clone()];
                        if finds_all {
                            paths.extend(temporary_files(&scratch.out));
                        }
                        for path in paths {
                            let kind = path.extension().map(|kind| kind.to_owned());
                            *seen.entry((kind, try_to_read(reader, &path))).or_insert(0) += 1;
                        }
                    }
                    seen
                }
            };
            let watches = [true, false].map(|finds_all| scope.spawn(watch(finds_all)));
            let mut failures = Vec::new();
            for round in 0..ROUNDS {
                let done = scratch.publish("restricted", &format!("new {round}"));
                let after = security_at(&restricted);
                if done.is_err() || after != before {
                    failures.push(format!("round {round}: {done:?}, {after:?} for {before:?}"));
                }
            }
            is_done.store(true, Ordering::Relaxed);
            (failures, watches.map(|watch| watch.join().unwrap()))
        });
        assert!(failures.is_empty(), "{}", failures.join("\n"));
        // 5 is ERROR_ACCESS_DENIED, and 2 ERROR_FILE_NOT_FOUND, of a name that is gone when it is
        // opened. A sharing violation would say that only that kept the account out.
        let is_expected = |code: &Result<(), _>| [Err(Some(5)), Err(Some(2))].contains(code);
        assert!(
            watched
                .iter()
                .flatten()
                .all(|((_, code), _)| is_expected(code)),
            "{watched:?}"
        );
        assert!(watched.iter().all(|seen| !seen.is_empty()));
        assert_eq!(saved_sddl(&restricted), told);
        let last = format!("new {}", ROUNDS - 1);
        assert_eq!(text_of(&restricted), last);
        assert_eq!(try_to_read(&reader, &restricted), Err(Some(5)));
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

    #[test]
    fn a_file_that_the_account_may_write_and_not_read_is_replaced_and_stays_unreadable() {
        if !accounts::are_allowed() {
            return;
        }
        let scratch = Scratch::shared("unread");
        let writer = account("unread");
        let grant = format!("{}:(OI)(CI)M", writer.name());
        icacls(&scratch.out, &["/grant"], &[&grant]);
        let [plain, streamed] = ["plain", "streamed"].map(|name| {
            let path = scratch.out.join(name);
            writer.run(|| fs::write(&path, "old")).unwrap().unwrap();
            path
        });
        let mut stream = streamed.clone().into_os_string();
        stream.push(":kept");
        fs::write(&stream, "stream").unwrap();
        let own = format!("{}:(W,D,RC,RA)", writer.name());
        for path in [&plain, &streamed] {
            let grants = ["*S-1-5-32-544:F", &own];
            icacls(path, &["/inheritance:r", "/grant:r"], &grants);
            assert_eq!(try_to_read(&writer, path), Err(Some(5)));
        }
        let before = [&plain, &streamed].map(|path| sddl(path));
        let done = writer.run(|| {
            let mut tried = None;
            let done = scratch.publish_with("plain", |mut file| {
                let found = File::open(&temporary_files(&scratch.out)[0]);
                tried = Some(found.map(drop).map_err(|error| error.raw_os_error()));
                file.write_all(b"new")
            });
            // Its streams can't be copied without reading them.
            (done, tried, scratch.publish("streamed", "new"))
        });
        let (done, tried, refused) = done.unwrap();
        done.unwrap();
        assert_eq!(
            tried,
            Some(Err(Some(5))),
            "while the new content is written"
        );
        let message = error(refused);
        assert!(message.contains("named streams"), "{message}");
        assert_eq!([text_of(&plain), text_of(&streamed)], ["new", "old"]);
        assert_eq!(fs::read_to_string(&stream).unwrap(), "stream");
        assert_eq!([&plain, &streamed].map(|path| sddl(path)), before);
        assert_eq!(try_to_read(&writer, &plain), Err(Some(5)));
        assert_eq!(names(&scratch.out), ["plain", "streamed"]);
    }
}
