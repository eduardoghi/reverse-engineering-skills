//! Every step is relative to a descriptor of DIR, so what happens to the path of DIR while it is
//! written doesn't send a file anywhere else. A rename never follows a link.
//!
//! The file that is replaced keeps its owner, group, mode, ACL and extended attributes, or isn't
//! replaced. The `security` attributes are the exception. The new file has the ones that the system
//! gives it, so a capability of the old one goes, as when it is written in place. A `trusted`
//! attribute isn't listed to who has no privilege over the system, so it is lost without a word.
//! Where the file system itself doesn't show what a file has, as `mount.rs` says, none is replaced.
//!
//! On Linux a new file is written without a name, where the system can, and is given its name when
//! it is complete, so nothing of it is left when the program is killed.

use std::cell::{Cell, OnceCell};
use std::ffi::{CStr, CString};
use std::fs::{File, Permissions};
use std::io;
#[cfg(target_os = "linux")]
use std::os::fd::AsRawFd;
use std::os::fd::{AsFd, OwnedFd};
use std::os::unix::fs::{MetadataExt, PermissionsExt, fchown};
use std::path::Path;

#[cfg(target_os = "linux")]
use rustix::fs::CWD;
use rustix::fs::{AtFlags, FileType, Mode, OFlags, Stat, XattrFlags};
use rustix::io::Errno;

#[cfg(any(target_os = "linux", target_vendor = "apple"))]
use super::mount::{Mount, check_is_told};
use super::{changed, not_kept};

/// The attribute that holds the ACL of a file on Linux.
const ACL: &CStr = c"system.posix_acl_access";

pub struct Folder {
    dir: OwnedFd,
    /// The mode and the owner of DIR, and the user that the program writes as.
    mode: u32,
    owner: u32,
    user: u32,
    /// What DIR is on. It is asked once, and only for a file that is replaced.
    #[cfg(any(target_os = "linux", target_vendor = "apple"))]
    mount: OnceCell<Option<Mount>>,
    /// Whether a new file is written without a name.
    #[cfg(target_os = "linux")]
    unnamed: Cell<bool>,
    /// Where the system lists the open files, by which one without a name is linked.
    #[cfg(target_os = "linux")]
    descriptors: &'static str,
}

/// The regular file that is replaced.
pub struct Old {
    /// What the system kept about it before anything was written.
    found: Stat,
    kept: Kept,
    /// Held open, so no other file gets its inode while the new one is written.
    _file: File,
}

/// What the new file gets from the one that it replaces.
struct Kept {
    owner: u32,
    group: u32,
    /// The permissions, without the set-user-ID, set-group-ID and sticky bits.
    mode: u32,
    attributes: Vec<(CString, Vec<u8>)>,
}

/// Which file a temporary one is, which only Windows looks at again.
pub struct Made;

impl Folder {
    pub fn open(path: &Path, _: &Cell<u32>) -> io::Result<Self> {
        // Only the right to pass through the folder is needed, as when a file is opened by its path.
        #[cfg(target_os = "linux")]
        let access = OFlags::PATH;
        #[cfg(not(target_os = "linux"))]
        let access = OFlags::RDONLY;
        let flags = access | OFlags::DIRECTORY | OFlags::CLOEXEC;
        let dir = File::from(rustix::fs::open(path, flags, Mode::empty())?);
        let info = dir.metadata()?;
        Ok(Self {
            dir: dir.into(),
            mode: info.mode(),
            owner: info.uid(),
            user: nix::unistd::geteuid().as_raw(),
            #[cfg(any(target_os = "linux", target_vendor = "apple"))]
            mount: OnceCell::new(),
            #[cfg(target_os = "linux")]
            unnamed: Cell::new(has_unnamed_files()),
            #[cfg(target_os = "linux")]
            descriptors: "/proc/self/fd",
        })
    }

    pub fn check_place(&self, path: &Path) -> io::Result<()> {
        let written = rustix::fs::fstat(&self.dir)?;
        match rustix::fs::stat(path) {
            Ok(found) if is_same(&found, &written) => Ok(()),
            _ => Err(io::Error::other(
                "the folder was moved or replaced during the extraction, so the files are in the \
                 one that was there when it started",
            )),
        }
    }

    /// What is under `name`, without following a link.
    fn stat(&self, name: &str) -> io::Result<Option<Stat>> {
        match rustix::fs::statat(&self.dir, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(found) => Ok(Some(found)),
            Err(Errno::NOENT) => Ok(None),
            Err(error) => Err(error.into()),
        }
    }

    pub fn existing(&self, name: &str, input: &Path) -> io::Result<Option<Old>> {
        let Some(found) = self.stat(name)? else {
            return Ok(None);
        };
        // Looked at first, since opening a device can do something to it.
        self.check_replaced(&found)?;
        // Opened for writing, so that what can't be written over stays refused. A pipe that took
        // the place of the file doesn't block.
        let flags =
            OFlags::WRONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::NOCTTY | OFlags::CLOEXEC;
        let file = match rustix::fs::openat(&self.dir, name, flags, Mode::empty()) {
            // Another program has a lease on it, as a file server does, and has to give it up.
            #[cfg(target_os = "linux")]
            Err(Errno::WOULDBLOCK) => self.open_leased(name)?,
            opened => opened?,
        };
        let file = File::from(file);
        let found = rustix::fs::fstat(&file)?;
        self.check_replaced(&found)?;
        if is_same(&found, &rustix::fs::stat(input)?) {
            return Err(io::Error::other("this is the file being read"));
        }
        #[cfg(any(target_os = "linux", target_vendor = "apple"))]
        check_is_told(
            self.mount
                .get_or_init(|| Mount::of(self.dir.as_fd()))
                .as_ref(),
            &file,
        )?;
        let info = file.metadata()?;
        let kept = Kept {
            owner: info.uid(),
            group: info.gid(),
            mode: info.mode() & 0o777,
            attributes: attributes(&file)?,
        };
        Ok(Some(Old {
            found,
            kept,
            _file: file,
        }))
    }

    /// Fails on what extract doesn't write over.
    fn check_replaced(&self, found: &Stat) -> io::Result<()> {
        check_is_file(found)?;
        if is_planted(self.mode, self.owner, found.st_uid, self.user) {
            return Err(refused("a file of another user in a shared sticky folder"));
        }
        Ok(())
    }

    /// Opens a file for writing and waits for its lease, as writing in place did. The file is found
    /// first without opening it, so nothing that takes its place, such as a pipe, is waited for.
    #[cfg(target_os = "linux")]
    fn open_leased(&self, name: &str) -> io::Result<OwnedFd> {
        let flags = OFlags::PATH | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let found = rustix::fs::openat(&self.dir, name, flags, Mode::empty())?;
        check_is_file(&rustix::fs::fstat(&found)?)?;
        let path = format!("{}/{}", self.descriptors, found.as_raw_fd());
        let flags = OFlags::WRONLY | OFlags::NOCTTY | OFlags::CLOEXEC;
        Ok(rustix::fs::open(path, flags, Mode::empty())?)
    }

    /// A new file gets the permissions that the umask leaves. One that replaces another is only of
    /// who extracts until it is complete.
    pub fn create(&self, name: &str, old: Option<&Old>) -> io::Result<(File, Made)> {
        let flags = OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW;
        let mut mode = Mode::RUSR | Mode::WUSR;
        if old.is_none() {
            mode |= Mode::RGRP | Mode::WGRP | Mode::ROTH | Mode::WOTH;
        }
        let file = rustix::fs::openat(&self.dir, name, flags | OFlags::CLOEXEC, mode)?;
        Ok((file.into(), Made))
    }

    /// A file that has no name in the folder, where the system has them. It goes away with its
    /// descriptor.
    #[cfg(target_os = "linux")]
    pub fn create_unnamed(&self) -> Option<File> {
        if !self.unnamed.get() {
            return None;
        }
        // It is read too, to be copied when it can't be linked.
        let flags = OFlags::RDWR | OFlags::TMPFILE | OFlags::CLOEXEC;
        let mode = Mode::RUSR | Mode::WUSR | Mode::RGRP | Mode::WGRP | Mode::ROTH | Mode::WOTH;
        let file = rustix::fs::openat(&self.dir, ".", flags, mode).ok();
        // A file system that doesn't have them isn't asked again.
        self.unnamed.set(file.is_some());
        file.map(File::from)
    }

    /// Gives a file that has no name one that is free. Returns false if the system doesn't link it.
    #[cfg(target_os = "linux")]
    pub fn name_unnamed(&self, file: &File, name: &str) -> io::Result<bool> {
        // Some file systems only tell when a descriptor is closed that the data doesn't fit.
        nix::unistd::close(file.try_clone()?)?;
        let source = format!("{}/{}", self.descriptors, file.as_raw_fd());
        match rustix::fs::linkat(CWD, source, &self.dir, name, AtFlags::SYMLINK_FOLLOW) {
            Ok(()) => Ok(true),
            Err(Errno::EXIST) => Err(changed()),
            Err(_) => {
                self.unnamed.set(false);
                Ok(false)
            }
        }
    }

    /// Nothing can fail here once the file has its name.
    pub fn commit(
        &self,
        file: File,
        temporary: &str,
        name: &str,
        old: Option<Old>,
    ) -> io::Result<io::Result<()>> {
        if let Some(old) = &old {
            keep(&file, &old.kept)?;
        }
        // Some file systems only tell at the end that the data doesn't fit, and dropping the file
        // wouldn't say it.
        nix::unistd::close(file)?;
        if let Some(old) = &old
            && !self
                .stat(name)?
                .is_some_and(|now| is_unchanged(&old.found, &now))
        {
            return Err(changed());
        }
        let replaces = old.is_some();
        // A network share can refuse a rename over a file that is open.
        drop(old);
        self.place(temporary, name, replaces).map(Ok)
    }

    /// Gives the temporary file its name. A new name is only taken if it is still free.
    fn place(&self, temporary: &str, name: &str, replaces: bool) -> io::Result<()> {
        if !replaces {
            return self.place_new(temporary, name);
        }
        Ok(rustix::fs::renameat(&self.dir, temporary, &self.dir, name)?)
    }

    fn place_new(&self, temporary: &str, name: &str) -> io::Result<()> {
        #[cfg(any(target_os = "linux", target_vendor = "apple"))]
        {
            use rustix::fs::RenameFlags;
            let flags = RenameFlags::NOREPLACE;
            match rustix::fs::renameat_with(&self.dir, temporary, &self.dir, name, flags) {
                Ok(()) => return Ok(()),
                Err(Errno::EXIST) => return Err(changed()),
                // The file system doesn't have this kind of rename, which each one says in its way.
                Err(_) => {}
            }
        }
        self.link_new(temporary, name)
    }

    fn link_new(&self, temporary: &str, name: &str) -> io::Result<()> {
        match rustix::fs::linkat(&self.dir, temporary, &self.dir, name, AtFlags::empty()) {
            Ok(()) => self.remove(temporary, &Made),
            Err(Errno::EXIST) => Err(changed()),
            // Nor hard links. A file that appears from here on is replaced.
            Err(_) => {
                if self.stat(name)?.is_some() {
                    return Err(changed());
                }
                Ok(rustix::fs::renameat(&self.dir, temporary, &self.dir, name)?)
            }
        }
    }

    pub fn remove(&self, name: &str, _: &Made) -> io::Result<()> {
        Ok(rustix::fs::unlinkat(&self.dir, name, AtFlags::empty())?)
    }
}

/// Whether two are the same file.
fn is_same(one: &Stat, other: &Stat) -> bool {
    (one.st_dev, one.st_ino) == (other.st_dev, other.st_ino)
}

/// Whether the file is the same, and nothing wrote to it or changed what the system keeps about it.
fn is_unchanged(before: &Stat, now: &Stat) -> bool {
    let kept = |found: &Stat| (found.st_mode, found.st_uid, found.st_gid, found.st_size);
    // The change time also moves with the attributes and the ACL.
    let times = |found: &Stat| {
        let written = (found.st_mtime, found.st_mtime_nsec);
        (written, found.st_ctime, found.st_ctime_nsec)
    };
    is_same(before, now) && kept(before) == kept(now) && times(before) == times(now)
}

/// Whether a file may have been put there by someone else to be written into. It is what Linux
/// refuses, with `fs.protected_regular` at 2, to an open that can create the file, as writing in
/// place did. A rename over the file doesn't ask, and root gets through it.
fn is_planted(folder_mode: u32, folder_owner: u32, owner: u32, user: u32) -> bool {
    let is_sticky = folder_mode & 0o1000 != 0;
    let is_shared = folder_mode & 0o022 != 0;
    is_sticky && is_shared && owner != folder_owner && owner != user
}

/// Whether a file without a name can be used. Before Linux 6.0 it didn't get the umask on a file
/// system without ACLs, and without /proc it can't be named.
#[cfg(target_os = "linux")]
fn has_unnamed_files() -> bool {
    std::fs::read_to_string("/proc/sys/kernel/osrelease").is_ok_and(|release| is_recent(&release))
}

#[cfg(target_os = "linux")]
fn is_recent(release: &str) -> bool {
    let major = release.split('.').next();
    major
        .and_then(|major| major.parse::<u32>().ok())
        .is_some_and(|major| major >= 6)
}

fn check_is_file(found: &Stat) -> io::Result<()> {
    let kind = match FileType::from_raw_mode(found.st_mode) {
        FileType::RegularFile => return Ok(()),
        FileType::Symlink => "a symbolic link",
        FileType::Directory => "a folder",
        FileType::Fifo => "a pipe",
        FileType::Socket => "a socket",
        FileType::CharacterDevice | FileType::BlockDevice => "a device",
        FileType::Unknown => "something that isn't a file",
    };
    Err(refused(kind))
}

fn refused(kind: &str) -> io::Error {
    let message = format!("{kind} is there, which extract doesn't write over");
    io::Error::other(message)
}

fn not_read(what: &str, error: Errno) -> io::Error {
    let error = io::Error::from(error);
    io::Error::new(error.kind(), format!("can't read {what}: {error}"))
}

/// The names of the extended attributes of a file, each one with a zero at its end.
pub fn attribute_names(file: impl AsFd) -> io::Result<Vec<u8>> {
    let file = file.as_fd();
    loop {
        let size = match rustix::fs::flistxattr_query(file) {
            Ok(size) => size,
            // The file system has none.
            Err(Errno::NOTSUP | Errno::NOSYS) => 0,
            Err(error) => return Err(not_read("its attributes", error)),
        };
        if size == 0 {
            return Ok(Vec::new());
        }
        let mut names = vec![0; size];
        match rustix::fs::flistxattr(file, &mut names[..]) {
            Ok(size) => {
                names.truncate(size);
                return Ok(names);
            }
            // One was added in between.
            Err(Errno::RANGE) => {}
            Err(error) => return Err(not_read("its attributes", error)),
        }
    }
}

/// The extended attributes of a file that go to the one that replaces it.
fn attributes(file: &File) -> io::Result<Vec<(CString, Vec<u8>)>> {
    let names = attribute_names(file)?;
    let names = names
        .split_inclusive(|byte| *byte == 0)
        .filter_map(|name| CStr::from_bytes_with_nul(name).ok())
        .filter(|name| !name.to_bytes().starts_with(b"security."));
    names
        .map(|name| {
            let attribute = || format!("its attribute {}", name.to_string_lossy());
            loop {
                let size = rustix::fs::fgetxattr_query(file, name)
                    .map_err(|error| not_read(&attribute(), error))?;
                let mut value = vec![0; size];
                if size > 0 {
                    match rustix::fs::fgetxattr(file, name, &mut value[..]) {
                        Ok(size) => value.truncate(size),
                        // It grew in between.
                        Err(Errno::RANGE) => continue,
                        Err(error) => return Err(not_read(&attribute(), error)),
                    }
                }
                return Ok((name.to_owned(), value));
            }
        })
        .collect()
}

fn is_acl(attribute: &&(CString, Vec<u8>)) -> bool {
    attribute.0.as_c_str() == ACL
}

/// Gives the new file what the old one had. It only gets more open as the last steps, and never
/// more than the old one was.
fn keep(file: &File, kept: &Kept) -> io::Result<()> {
    let now = file.metadata()?;
    let owner = (now.uid() != kept.owner).then_some(kept.owner);
    let group = (now.gid() != kept.group).then_some(kept.group);
    if owner.is_some() || group.is_some() {
        fchown(file, owner, group).map_err(|error| not_kept("owner and group", error))?;
    }
    let has = attributes(file)?;
    // The ACL comes last, since it can take the write access that the other attributes ask for.
    let (lists, others): (Vec<_>, Vec<_>) = kept.attributes.iter().partition(is_acl);
    for attribute in others.into_iter().chain(lists.iter().copied()) {
        if !has.contains(attribute) {
            let (name, value) = attribute;
            rustix::fs::fsetxattr(file, name.as_c_str(), value, XattrFlags::empty()).map_err(
                |error| {
                    let what = format!("extended attribute {}", name.to_string_lossy());
                    not_kept(&what, error.into())
                },
            )?;
        }
    }
    // A default ACL of the folder gave the new file one that the old file doesn't have.
    if lists.is_empty() && has.iter().any(|attribute| is_acl(&attribute)) {
        rustix::fs::fremovexattr(file, ACL)
            .map_err(|error| not_kept("extended attributes", error.into()))?;
    }
    // A file system without permissions, such as FAT, can refuse to set them, even the same ones.
    if file.metadata()?.mode() & 0o7777 != kept.mode {
        file.set_permissions(Permissions::from_mode(kept.mode))
            .map_err(|error| not_kept("permissions", error))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::io::Write;
    use std::os::unix::fs::symlink;
    use std::path::PathBuf;

    use rustix::fs::{CWD, XattrFlags, mknodat, setxattr};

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
            let (input, out) = (root.join("input"), root.join("parent/out"));
            fs::create_dir_all(&out).unwrap();
            fs::write(&input, "input").unwrap();
            Self { root, input, out }
        }

        /// Publishes `name` with what `fill` does to the file.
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

        /// The output folder, where a new file is written under a temporary name, as where the
        /// system doesn't have files without one.
        fn output_without_unnamed_files(&self) -> Output {
            let output = Output::open(&self.out).unwrap();
            #[cfg(target_os = "linux")]
            output.system.unnamed.set(false);
            output
        }

        /// The names in the output folder.
        fn names(&self) -> Vec<String> {
            names(&self.out)
        }

        /// A file of the output folder, with this mode.
        fn old(&self, name: &str, mode: u32) -> PathBuf {
            let path = self.out.join(name);
            fs::write(&path, "old").unwrap();
            fs::set_permissions(&path, Permissions::from_mode(mode)).unwrap();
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

    fn text(path: &Path) -> String {
        fs::read_to_string(path).unwrap()
    }

    fn mode(path: &Path) -> u32 {
        fs::symlink_metadata(path).unwrap().mode() & 0o7777
    }

    fn error(done: io::Result<()>) -> String {
        done.unwrap_err().to_string()
    }

    /// The value of an attribute, if the file has it.
    fn attribute(path: &Path, name: &str) -> Option<Vec<u8>> {
        let mut value = [0; 256];
        match rustix::fs::getxattr(path, name, &mut value[..]) {
            Ok(size) => Some(value[..size].to_vec()),
            Err(Errno::NODATA) => None,
            Err(error) => panic!("can't read {name}: {error}"),
        }
    }

    fn set_attribute(path: &Path, name: &str, value: &[u8]) {
        setxattr(path, name, value, XattrFlags::empty()).unwrap_or_else(|error| {
            panic!("the file system of TMPDIR doesn't take the attribute {name}: {error}")
        });
    }

    /// An ACL as Linux stores it, that also names a user who can read and write. Only the user of
    /// the test is sure to exist in a container.
    fn access_list(user: u32) -> Vec<u8> {
        let entries: [(u16, u16, u32); 5] = [
            (0x01, 6, u32::MAX),
            (0x02, 6, user),
            (0x04, 4, u32::MAX),
            (0x10, 6, u32::MAX),
            (0x20, 0, u32::MAX),
        ];
        let mut list = 2_u32.to_le_bytes().to_vec();
        for (tag, permissions, id) in entries {
            list.extend(tag.to_le_bytes());
            list.extend(permissions.to_le_bytes());
            list.extend(id.to_le_bytes());
        }
        list
    }

    /// Permissions don't hold back the superuser.
    fn is_superuser(scratch: &Scratch) -> bool {
        let found = fs::metadata(&scratch.input).unwrap();
        found.uid() == 0
    }

    #[test]
    fn a_file_has_its_name_only_when_it_is_complete() {
        let scratch = Scratch::new("complete");
        let old = scratch.old("old", 0o644);
        for (name, before) in [("old", Some("old")), ("new", None)] {
            let path = scratch.out.join(name);
            scratch
                .publish_with(name, |mut file| {
                    file.write_all(b"half")?;
                    assert_eq!(fs::read_to_string(&path).ok().as_deref(), before);
                    // One that replaces another is only of who extracts.
                    let mode = file.metadata()?.mode() & 0o7777;
                    assert!(before.is_none() || mode == 0o600, "{mode:o}");
                    file.write_all(b" and the rest")
                })
                .unwrap();
            assert_eq!(text(&path), "half and the rest");
        }
        assert_eq!(scratch.names(), ["new", "old"]);
        assert_eq!(text(&old), "half and the rest");
    }

    #[test]
    fn a_failure_leaves_the_old_file_as_it_was() {
        let scratch = Scratch::new("failure");
        let old = scratch.old("old", 0o640);
        let inode = fs::metadata(&old).unwrap().ino();
        for name in ["old", "new"] {
            let done = scratch.publish_with(name, |mut file| {
                file.write_all(b"half")?;
                Err(io::Error::other("the input ended"))
            });
            assert_eq!(error(done), "the input ended");
        }
        assert_eq!(scratch.names(), ["old"]);
        assert_eq!((&*text(&old), mode(&old)), ("old", 0o640));
        assert_eq!(fs::metadata(&old).unwrap().ino(), inode);
    }

    #[cfg(any(target_os = "linux", target_vendor = "apple"))]
    #[test]
    fn nothing_is_replaced_on_a_mount_that_does_not_tell() {
        let scratch = Scratch::new("untold");
        let old = scratch.old("old", 0o644);
        // macOS knows a share by another name.
        let share = Mount::find("7 1 0:9 / /mnt rw - smbfs //server/share rw", "7");
        assert!(share.is_some());
        for mount in [share, None] {
            let output = Output::open(&scratch.out).unwrap();
            output.system.mount.set(mount).unwrap();
            let fill = |mut file: &File| file.write_all(b"new");
            let publish = |name| output.publish(name, &scratch.input, |error| error, fill);
            let message = error(publish("old"));
            assert!(
                message.starts_with("this folder doesn't tell whether the old one has an owner"),
                "{message}"
            );
            publish("new").unwrap();
            assert_eq!(
                (&*text(&old), scratch.names()),
                ("old", vec!["new".into(), "old".into()])
            );
            fs::remove_file(scratch.out.join("new")).unwrap();
        }
    }

    #[test]
    fn a_rename_that_fails_leaves_the_old_file() {
        let scratch = Scratch::new("rename");
        let old = scratch.old("old", 0o644);
        let output = scratch.output_without_unnamed_files();
        for name in ["old", "new"] {
            let done = output.publish(
                name,
                &scratch.input,
                |error| error,
                |_| {
                    let temporary = scratch.names().into_iter().find(|name| name != "old");
                    fs::remove_file(scratch.out.join(temporary.unwrap()))
                },
            );
            assert_eq!(error(done), "No such file or directory (os error 2)");
        }
        assert_eq!((scratch.names(), &*text(&old)), (vec!["old".into()], "old"));
    }

    #[test]
    fn only_a_regular_file_is_replaced() {
        let scratch = Scratch::new("kinds");
        let outside = scratch.root.join("outside");
        fs::write(&outside, "outside").unwrap();
        let inside = scratch.old("inside", 0o644);
        let at = |name: &str| scratch.out.join(name);
        let special = |name: &str, kind: FileType| {
            mknodat(CWD, at(name), kind, Mode::RUSR | Mode::WUSR, 0).unwrap();
        };
        symlink(&outside, at("out")).unwrap();
        symlink(scratch.root.join("nothing"), at("dangling")).unwrap();
        symlink("inside", at("in")).unwrap();
        symlink("loop", at("loop")).unwrap();
        symlink("/dev/null", at("null")).unwrap();
        // Without a reader, opening it to write would fail, and with O_NONBLOCK left out it would
        // wait forever.
        special("pipe", FileType::Fifo);
        special("socket", FileType::Socket);
        fs::create_dir(at("folder")).unwrap();
        let there = scratch.names();
        for (name, kind) in [
            ("out", "a symbolic link"),
            ("dangling", "a symbolic link"),
            ("in", "a symbolic link"),
            ("loop", "a symbolic link"),
            ("null", "a symbolic link"),
            ("pipe", "a pipe"),
            ("socket", "a socket"),
            ("folder", "a folder"),
        ] {
            let done = scratch.publish_with(name, |_| panic!("{name} was written"));
            let message = format!("{kind} is there, which extract doesn't write over");
            assert_eq!(error(done), message, "{name}");
        }
        assert_eq!(scratch.names(), there);
        assert_eq!((&*text(&outside), &*text(&inside)), ("outside", "old"));
        assert!(!scratch.root.join("nothing").exists());
    }

    #[test]
    fn a_replaced_file_keeps_its_permissions_without_the_special_bits() {
        let scratch = Scratch::new("modes");
        for (before, after) in [
            (0o600, 0o600),
            (0o644, 0o644),
            (0o666, 0o666),
            (0o755, 0o755),
            (0o4755, 0o755),
            (0o2775, 0o775),
            (0o1604, 0o604),
        ] {
            let name = format!("{before:o}");
            let path = scratch.old(&name, before);
            scratch.publish(&name, "new").unwrap();
            assert_eq!(mode(&path), after, "{before:o}");
        }
        // A new file has the permissions that the umask leaves, as before.
        scratch.publish("new", "new").unwrap();
        let usual = scratch.root.join("usual");
        fs::write(&usual, "").unwrap();
        assert_eq!(mode(&scratch.out.join("new")), mode(&usual));
    }

    #[test]
    fn what_can_not_be_written_over_is_refused() {
        let scratch = Scratch::new("refused");
        let cases: &[(&str, u32)] = match is_superuser(&scratch) {
            true => &[],
            false => &[("read-only", 0o400), ("only-others", 0o464)],
        };
        for &(name, mode) in cases {
            let path = scratch.old(name, mode);
            let done = scratch.publish(name, "new");
            assert_eq!(error(done), "Permission denied (os error 13)", "{name}");
            assert_eq!(text(&path), "old");
        }
        // A shell that waits for a line, which is one program under any name.
        let running = scratch.out.join("running");
        fs::copy("/bin/sh", &running).unwrap();
        let mut command = std::process::Command::new(&running);
        command.args(["-c", "read line"]);
        command.stdin(std::process::Stdio::piped());
        // A test that starts a program at the same time holds the copy open for a moment.
        let mut child = loop {
            match command.spawn() {
                Err(error) if error.kind() == io::ErrorKind::ExecutableFileBusy => {
                    std::thread::yield_now();
                }
                child => break child.unwrap(),
            }
        };
        let done = scratch.publish("running", "new");
        child.kill().unwrap();
        child.wait().unwrap();
        assert_eq!(error(done), "Text file busy (os error 26)");
        assert_eq!(scratch.names().len(), cases.len() + 1);
    }

    #[test]
    fn the_input_is_never_replaced() {
        let scratch = Scratch::new("input");
        fs::hard_link(&scratch.input, scratch.out.join("linked")).unwrap();
        fs::rename(&scratch.input, scratch.out.join("input")).unwrap();
        let input = scratch.out.join("input");
        let output = Output::open(&scratch.out).unwrap();
        for name in ["input", "linked"] {
            let done = output.publish(name, &input, |error| error, |_| panic!("{name}"));
            assert_eq!(error(done), "this is the file being read", "{name}");
        }
        assert_eq!(text(&input), "input");
        assert_eq!(scratch.names(), ["input", "linked"]);
    }

    #[test]
    fn the_other_names_of_a_replaced_file_keep_the_old_content() {
        let scratch = Scratch::new("hard");
        let old = scratch.old("old", 0o644);
        let other = scratch.root.join("other");
        fs::hard_link(&old, &other).unwrap();
        scratch.publish("old", "new").unwrap();
        assert_eq!((&*text(&old), &*text(&other)), ("new", "old"));
    }

    #[test]
    fn a_folder_without_the_right_to_write_refuses_even_a_file_that_can_be_written() {
        let scratch = Scratch::new("folder");
        if is_superuser(&scratch) {
            return;
        }
        let old = scratch.old("old", 0o666);
        fs::set_permissions(&scratch.out, Permissions::from_mode(0o555)).unwrap();
        let done = [scratch.publish("old", "new"), scratch.publish("new", "new")];
        fs::set_permissions(&scratch.out, Permissions::from_mode(0o755)).unwrap();
        for done in done {
            assert_eq!(error(done), "Permission denied (os error 13)");
        }
        assert_eq!((scratch.names(), &*text(&old)), (vec!["old".into()], "old"));
    }

    #[test]
    fn a_temporary_name_that_is_taken_is_left_alone() {
        let scratch = Scratch::new("taken");
        let outside = scratch.root.join("outside");
        fs::write(&outside, "outside").unwrap();
        let temporary = |number| {
            let name = format!(".hsp-unpack-{}-{number}.part", std::process::id());
            scratch.out.join(name)
        };
        fs::write(temporary(0), "of someone").unwrap();
        symlink(&outside, temporary(1)).unwrap();
        let publish = |name: &str| {
            let output = scratch.output_without_unnamed_files();
            let fill = |mut file: &File| file.write_all(name.as_bytes());
            output.publish(name, &scratch.input, |error| error, fill)
        };
        publish("new").unwrap();
        assert_eq!(text(&temporary(0)), "of someone");
        assert_eq!(text(&outside), "outside");
        assert_eq!(scratch.names().len(), 3);
        for number in 2..100 {
            fs::write(temporary(number), "of someone").unwrap();
        }
        let done = publish("more");
        assert_eq!(
            error(done),
            "every name tried for the temporary file is taken"
        );
        assert_eq!(scratch.names().len(), 101);
    }

    /// The folder that `swapped` is, or one above it, is moved away while the file is written, and
    /// a link to another folder takes its place.
    #[test]
    fn a_folder_that_is_swapped_does_not_send_the_file_elsewhere() {
        for swapped in ["parent/out", "parent"] {
            for replaces in [false, true] {
                let test = format!("swap-{}-{replaces}", swapped.len());
                let scratch = Scratch::new(&test);
                let elsewhere = scratch.root.join("elsewhere");
                // Where the path of DIR leads after the swap.
                let victim = if swapped == "parent" {
                    elsewhere.join("out")
                } else {
                    elsewhere.clone()
                };
                fs::create_dir_all(&victim).unwrap();
                fs::write(victim.join("name"), "victim").unwrap();
                if replaces {
                    scratch.old("name", 0o644);
                }
                let output = Output::open(&scratch.out).unwrap();
                let at = scratch.root.join(swapped);
                let moved = scratch.root.join("moved");
                output
                    .publish(
                        "name",
                        &scratch.input,
                        |error| error,
                        |mut file| {
                            fs::rename(&at, &moved)?;
                            symlink(&elsewhere, &at)?;
                            file.write_all(b"new")
                        },
                    )
                    .unwrap();
                let written = if swapped == "parent" {
                    moved.join("out")
                } else {
                    moved
                };
                assert_eq!(names(&written), ["name"], "{test}");
                assert_eq!(text(&written.join("name")), "new", "{test}");
                assert_eq!(names(&victim), ["name"], "{test}");
                assert_eq!(text(&victim.join("name")), "victim", "{test}");
                let place = error(output.check_place(&scratch.out));
                assert!(place.starts_with("the folder was moved"), "{place}");
            }
        }
    }

    #[test]
    fn a_folder_that_stays_is_still_in_place_through_a_link() {
        let scratch = Scratch::new("place");
        let link = scratch.root.join("link");
        symlink(&scratch.out, &link).unwrap();
        let output = Output::open(&link).unwrap();
        output
            .publish("name", &scratch.input, |error| error, |_| Ok(()))
            .unwrap();
        output.check_place(&link).unwrap();
        assert_eq!(scratch.names(), ["name"]);
    }

    /// Something else is put under the name while the file is written.
    #[test]
    fn a_destination_that_changes_while_written_is_left_alone() {
        let scratch = Scratch::new("changes");
        let outside = scratch.root.join("outside");
        fs::write(&outside, "outside").unwrap();
        let link = |path: &Path| symlink(&outside, path);
        let file = |path: &Path| fs::write(path, "someone");
        let pipe = |path: &Path| Ok(mknodat(CWD, path, FileType::Fifo, Mode::RUSR, 0)?);
        let changed = changed().to_string();
        type Put<'a> = &'a dyn Fn(&Path) -> io::Result<()>;
        let cases: [(&str, bool, Put); 5] = [
            ("new-link", false, &link),
            ("new-file", false, &file),
            ("old-link", true, &link),
            ("old-file", true, &file),
            ("old-pipe", true, &pipe),
        ];
        for (name, replaces, put) in cases {
            if replaces {
                scratch.old(name, 0o644);
            }
            let path = scratch.out.join(name);
            let done = scratch.publish_with(name, |_| {
                if replaces {
                    // Kept under another name, so that its inode isn't the one of what comes.
                    fs::rename(&path, scratch.root.join(name))?;
                }
                put(&path)
            });
            assert_eq!(error(done), changed, "{name}");
            let kind = fs::symlink_metadata(&path).unwrap().file_type();
            assert_eq!(kind.is_symlink(), name.ends_with("link"), "{name}");
        }
        assert_eq!(text(&outside), "outside");
        assert_eq!(text(&scratch.out.join("new-file")), "someone");
        assert_eq!(text(&scratch.out.join("old-file")), "someone");
        // No temporary file is left.
        assert_eq!(scratch.names().len(), 5);
        // A file that was removed isn't put back.
        let gone = scratch.old("gone", 0o644);
        let done = scratch.publish_with("gone", |_| fs::remove_file(&gone));
        assert_eq!(error(done), changed);
        assert!(!gone.exists());
    }

    #[test]
    fn a_file_that_is_written_to_meanwhile_is_left_alone() {
        let scratch = Scratch::new("written");
        type Change<'a> = &'a dyn Fn(&Path) -> io::Result<()>;
        let append = |path: &Path| {
            let mut file = fs::OpenOptions::new().append(true).open(path)?;
            file.write_all(b" and more")
        };
        let close = |path: &Path| fs::set_permissions(path, Permissions::from_mode(0o600));
        let touch = |path: &Path| {
            let file = fs::OpenOptions::new().write(true).open(path)?;
            file.set_modified(std::time::SystemTime::UNIX_EPOCH)
        };
        let label = |path: &Path| {
            set_attribute(path, "user.note", b"new");
            Ok(())
        };
        let name_again = |path: &Path| fs::hard_link(path, path.with_extension("other"));
        let cases: [(&str, &str, Change); 5] = [
            ("appended", "old and more", &append),
            ("closed", "old", &close),
            ("touched", "old", &touch),
            ("labelled", "old", &label),
            ("linked", "old", &name_again),
        ];
        for (name, after, change) in cases {
            let path = scratch.old(name, 0o644);
            let done = scratch.publish_with(name, |mut file| {
                change(&path)?;
                file.write_all(b"new")
            });
            assert_eq!(error(done), changed().to_string(), "{name}");
            assert_eq!(text(&path), after, "{name}");
        }
        assert_eq!(mode(&scratch.out.join("closed")), 0o600);
        // No temporary file is left.
        assert_eq!(scratch.names().len(), cases.len() + 1);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn the_old_file_is_held_until_the_new_one_is_in_place() {
        let scratch = Scratch::new("kept-open");
        let old = scratch.old("old", 0o644);
        let removed = PathBuf::from(format!("{} (deleted)", old.display()));
        let done = scratch.publish_with("old", |_| {
            fs::remove_file(&old)?;
            let mut open = fs::read_dir("/proc/self/fd")?.filter_map(Result::ok);
            assert!(open.any(|entry| fs::read_link(entry.path()).is_ok_and(|to| to == removed)));
            Ok(())
        });
        assert_eq!(error(done), changed().to_string());
    }

    #[test]
    fn the_file_of_someone_else_in_a_shared_folder_is_not_replaced() {
        let scratch = Scratch::new("planted");
        let old = scratch.old("old", 0o666);
        // Only the user of the test is sure to exist, so it is the folder that is said to be of
        // others, and the program to run as one more.
        let mut output = Output::open(&scratch.out).unwrap();
        let user = output.system.user;
        output.system.mode = 0o41777;
        output.system.owner = user.wrapping_add(1);
        output.system.user = user.wrapping_add(2);
        let done = output.publish("old", &scratch.input, |error| error, |_| panic!("written"));
        assert_eq!(
            error(done),
            "a file of another user in a shared sticky folder is there, which extract doesn't \
             write over"
        );
        assert_eq!(text(&old), "old");
        assert_eq!(scratch.names(), ["old"]);
    }

    #[test]
    fn a_file_is_planted_only_by_another_user_in_a_shared_sticky_folder() {
        let (folder, file, user) = (1, 2, 3);
        for (mode, owner, writer, planted) in [
            (0o1777, file, user, true),
            (0o1775, file, user, true),
            (0o1757, file, user, true),
            // Of the owner of the folder, or of who extracts.
            (0o1777, folder, user, false),
            (0o1777, user, user, false),
            // Root is one more user.
            (0o1777, file, 0, true),
            (0o1777, folder, 0, false),
            // Not sticky, or only the owner can write.
            (0o0777, file, user, false),
            (0o1755, file, user, false),
        ] {
            let found = is_planted(0o40000 | mode, folder, owner, writer);
            assert_eq!(found, planted, "{mode:o} {owner} {writer}");
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_new_file_has_no_name_while_it_is_written() {
        let scratch = Scratch::new("unnamed");
        scratch
            .publish_with("new", |mut file| {
                assert_eq!(scratch.names(), [""; 0]);
                file.write_all(b"new")
            })
            .unwrap();
        assert_eq!(scratch.names(), ["new"]);
        assert_eq!(text(&scratch.out.join("new")), "new");
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_new_file_that_can_not_be_linked_is_copied() {
        let scratch = Scratch::new("copied");
        let mut output = Output::open(&scratch.out).unwrap();
        output.system.descriptors = "/proc/self/none";
        for name in ["first", "second"] {
            let fill = |mut file: &File| file.write_all(name.as_bytes());
            output
                .publish(name, &scratch.input, |error| error, fill)
                .unwrap();
            assert_eq!(text(&scratch.out.join(name)), name);
        }
        assert_eq!(scratch.names(), ["first", "second"]);
        // It isn't tried again.
        assert!(!output.system.unnamed.get());
    }

    /// The mode, group and ACL that the folder gives don't depend on the way that is taken.
    #[test]
    fn a_new_file_is_the_same_with_and_without_a_name_while_written() {
        let scratch = Scratch::new("same");
        fs::set_permissions(&scratch.out, Permissions::from_mode(0o2770)).unwrap();
        let user = fs::metadata(&scratch.input).unwrap().uid();
        for acl in [false, true] {
            if acl {
                set_attribute(&scratch.out, "system.posix_acl_default", &access_list(user));
            }
            scratch.publish(&format!("unnamed-{acl}"), "new").unwrap();
            let output = scratch.output_without_unnamed_files();
            let name = format!("named-{acl}");
            output
                .publish(&name, &scratch.input, |error| error, |_| Ok(()))
                .unwrap();
            let found = |name: String| {
                let path = scratch.out.join(name);
                let info = fs::metadata(&path).unwrap();
                let list = attributes(&File::open(&path).unwrap()).unwrap();
                (info.mode(), info.gid(), list)
            };
            let one = found(format!("unnamed-{acl}"));
            assert_eq!(one, found(name), "with an ACL: {acl}");
            assert_eq!(one.2.iter().any(|attribute| is_acl(&attribute)), acl);
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn files_without_a_name_are_used_from_linux_6() {
        for (release, recent) in [
            ("6.0.0\n", true),
            ("7.3.8-arch1-1", true),
            ("5.15.0-100-generic", false),
            ("4.18.0", false),
            ("", false),
        ] {
            assert_eq!(is_recent(release), recent, "{release:?}");
        }
    }

    /// What comes after the last look at the destination is met by the rename itself.
    #[test]
    fn a_link_that_comes_at_the_last_moment_is_not_followed() {
        let scratch = Scratch::new("last");
        let outside = scratch.root.join("outside");
        fs::write(&outside, "outside").unwrap();
        let folder = super::Folder::open(&scratch.out, &Cell::new(0)).unwrap();
        for replaces in [false, true] {
            let name = format!("name-{replaces}");
            symlink(&outside, scratch.out.join(&name)).unwrap();
            fs::write(scratch.out.join("temporary"), "new").unwrap();
            let done = folder.place("temporary", &name, replaces);
            assert_eq!(done.is_ok(), replaces, "{done:?}");
            assert_eq!(text(&outside), "outside");
        }
        assert!(scratch.out.join("name-false").is_symlink());
        assert!(!scratch.out.join("name-true").is_symlink());
        assert_eq!(text(&scratch.out.join("name-true")), "new");
    }

    /// For the file systems without a rename that doesn't replace.
    #[test]
    fn a_new_name_is_taken_with_a_hard_link_only_when_it_is_free() {
        let scratch = Scratch::new("linked");
        let taken = scratch.old("taken", 0o644);
        let folder = super::Folder::open(&scratch.out, &Cell::new(0)).unwrap();
        fs::write(scratch.out.join("temporary"), "new").unwrap();
        let done = folder.link_new("temporary", "taken");
        assert_eq!(error(done), changed().to_string());
        folder.link_new("temporary", "free").unwrap();
        assert_eq!(scratch.names(), ["free", "taken"]);
        assert_eq!(text(&taken), "old");
        assert_eq!(text(&scratch.out.join("free")), "new");
    }

    #[test]
    fn a_replaced_file_keeps_its_attributes() {
        let scratch = Scratch::new("attributes");
        let old = scratch.old("old", 0o644);
        set_attribute(&old, "user.note", b"kept");
        set_attribute(&old, "user.empty", b"");
        scratch.publish("old", "new").unwrap();
        assert_eq!(attribute(&old, "user.note").as_deref(), Some(&b"kept"[..]));
        assert_eq!(attribute(&old, "user.empty").as_deref(), Some(&b""[..]));
    }

    #[test]
    fn an_attribute_that_can_not_be_kept_leaves_the_old_file() {
        let scratch = Scratch::new("not-kept");
        if is_superuser(&scratch) {
            return;
        }
        let old = scratch.old("old", 0o644);
        set_attribute(&old, "user.note", b"kept");
        // Without the right to write it, the new file takes no attribute.
        let done = scratch.publish_with("old", |file| {
            file.set_permissions(Permissions::from_mode(0o400))
        });
        let message = "a new file can't keep the extended attribute user.note of the old one \
                       (Permission denied (os error 13)), so the old one stays";
        assert_eq!(error(done), message);
        assert_eq!((scratch.names(), &*text(&old)), (vec!["old".into()], "old"));
        assert_eq!(attribute(&old, "user.note").as_deref(), Some(&b"kept"[..]));
    }

    #[test]
    fn a_replaced_file_keeps_its_access_list_and_gets_none_from_the_folder() {
        let scratch = Scratch::new("acl");
        let plain = scratch.old("plain", 0o640);
        let listed = scratch.old("listed", 0o640);
        let list = access_list(fs::metadata(&listed).unwrap().uid());
        set_attribute(&listed, "system.posix_acl_access", &list);
        let before = (mode(&listed), attribute(&listed, "system.posix_acl_access"));
        set_attribute(&scratch.out, "system.posix_acl_default", &list);
        for name in ["plain", "listed"] {
            scratch
                .publish_with(name, |file| {
                    // The mask of the list that the folder gave it lets nobody else in.
                    assert_eq!(file.metadata()?.mode() & 0o077, 0);
                    Ok(())
                })
                .unwrap();
        }
        assert_eq!(attribute(&plain, "system.posix_acl_access"), None);
        assert_eq!(mode(&plain), 0o640);
        let after = (mode(&listed), attribute(&listed, "system.posix_acl_access"));
        assert_eq!(after, before);
        // A new file gets the list of the folder, as before.
        scratch.publish("new", "new").unwrap();
        let new = scratch.out.join("new");
        assert!(attribute(&new, "system.posix_acl_access").is_some());
    }

    #[test]
    fn a_replaced_file_keeps_its_group() {
        let scratch = Scratch::new("group");
        let old = scratch.old("old", 0o664);
        let own = fs::metadata(&old).unwrap().gid();
        let status = text(Path::new("/proc/self/status"));
        let groups = status.lines().find_map(|line| line.strip_prefix("Groups:"));
        let groups = groups.unwrap().split_whitespace();
        let mut others = groups.filter_map(|group| group.parse().ok());
        let Some(other) = others.find(|group| *group != own) else {
            return;
        };
        // A container can show a group that it doesn't let a file have.
        if std::os::unix::fs::chown(&old, None, Some(other)).is_err() {
            return;
        }
        scratch.publish("old", "new").unwrap();
        assert_eq!(fs::metadata(&old).unwrap().gid(), other);
    }

    #[test]
    fn an_owner_that_can_not_be_kept_is_an_error() {
        let scratch = Scratch::new("owner");
        if is_superuser(&scratch) {
            return;
        }
        let file = File::create(scratch.out.join("new")).unwrap();
        let found = file.metadata().unwrap();
        let kept = Kept {
            owner: found.uid() + 1,
            group: found.gid(),
            mode: 0o644,
            attributes: Vec::new(),
        };
        // The system says why in its own way, such as in a container without that user.
        let message = error(keep(&file, &kept));
        let start = "a new file can't keep the owner and group of the old one (";
        assert!(message.starts_with(start), "{message}");
    }
}
