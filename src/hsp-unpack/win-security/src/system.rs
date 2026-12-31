//! Each `unsafe` block is one call. A handle comes from a `&File`, so it is open during the call, and
//! the memory that a call reads or writes is a variable of the function that makes it. No function
//! keeps a pointer after it returns.

use std::fs::File;
use std::io;
use std::mem::size_of;
use std::os::windows::ffi::OsStrExt;
use std::os::windows::io::{AsRawHandle, FromRawHandle};
use std::path::Path;
use std::ptr;

use windows_sys::Win32::Foundation::{
    ERROR_INSUFFICIENT_BUFFER, ERROR_INVALID_FUNCTION, ERROR_NOT_SUPPORTED, GENERIC_WRITE,
    INVALID_HANDLE_VALUE,
};
use windows_sys::Win32::Security::{
    ATTRIBUTE_SECURITY_INFORMATION, DACL_SECURITY_INFORMATION, GROUP_SECURITY_INFORMATION,
    GetKernelObjectSecurity, LABEL_SECURITY_INFORMATION, OWNER_SECURITY_INFORMATION,
    SCOPE_SECURITY_INFORMATION, SECURITY_ATTRIBUTES, SetKernelObjectSecurity,
};
use windows_sys::Win32::Storage::FileSystem::{
    BY_HANDLE_FILE_INFORMATION, CREATE_NEW, CreateFileW, FILE_FLAG_OPEN_REPARSE_POINT,
    FILE_ID_INFO, FileIdInfo, GetFileInformationByHandle, GetFileInformationByHandleEx,
    MoveFileExW, ReplaceFileW,
};
use windows_sys::core::BOOL;

use crate::Security;

/// What `READ_CONTROL` lets a program read. The rest of the SACL takes a privilege.
const READABLE: u32 = OWNER_SECURITY_INFORMATION
    | GROUP_SECURITY_INFORMATION
    | DACL_SECURITY_INFORMATION
    | LABEL_SECURITY_INFORMATION
    | ATTRIBUTE_SECURITY_INFORMATION
    | SCOPE_SECURITY_INFORMATION;
/// More than two lists of 64 KiB, the most that one can have, and two SIDs.
const LARGEST: u32 = 1 << 18;
/// The attributes of a file, in what `CreateFileW` takes together with its own flags.
const ATTRIBUTES: u32 = 0x7FFF;

/// Which file of the machine one is, by its volume and its number there. It is only sure while a
/// handle to the file is open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Identity {
    volume: u64,
    file: Number,
}

/// ReFS has files whose number only fits the long kind, and FAT has only the short one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Number {
    Long([u8; 16]),
    Short(u32, u32),
}

/// The security of a file that was opened with `READ_CONTROL`, or `None` when its file system says
/// that it has no such thing.
pub fn security(file: &File) -> io::Result<Option<Security>> {
    // Windows wants a descriptor aligned as a pointer.
    let mut buffer = vec![0_u64; 64];
    loop {
        let size = size_of_val(buffer.as_slice()) as u32;
        let mut needed = 0;
        // SAFETY: the handle is open. `buffer` can be written for the `size` bytes that the call is
        // told, and is aligned. `needed` can be written too.
        let done = unsafe {
            GetKernelObjectSecurity(
                file.as_raw_handle(),
                READABLE,
                buffer.as_mut_ptr().cast(),
                size,
                &mut needed,
            )
        };
        let error = match check(done) {
            Ok(()) => {
                let bytes: Vec<_> = buffer.into_iter().flat_map(u64::to_ne_bytes).collect();
                let security = Security::parse(&bytes);
                return security.map(Some).ok_or_else(|| {
                    io::Error::other("Windows gave an access list that isn't understood")
                });
            }
            Err(error) => error,
        };
        // It is asked again with room for it, which can be too little if it grew meanwhile.
        if is(&error, ERROR_INSUFFICIENT_BUFFER) && size < needed && needed <= LARGEST {
            buffer.resize((needed as usize).div_ceil(size_of::<u64>()), 0);
        } else if has_no_security(&error) {
            return Ok(None);
        } else {
            return Err(error);
        }
    }
}

/// A file system that knows nothing about access answers with one of these.
fn has_no_security(error: &io::Error) -> bool {
    is(error, ERROR_INVALID_FUNCTION) || is(error, ERROR_NOT_SUPPORTED)
}

/// Creates a file that isn't there, to be written, and shares it with nobody. With `security`, it
/// has that owner and that access from the start and gets no access from the folder. `attributes` are
/// the ones of the file.
///
/// It may still not get them, as on a file system without them, so what it got has to be read back.
pub fn create_new(path: &Path, security: Option<&Security>, attributes: u32) -> io::Result<File> {
    let path = wide(path)?;
    let mut descriptor = security.map(|security| aligned(&security.for_new_file()));
    let pointer = descriptor.as_mut().map(|words| words.as_mut_ptr().cast());
    let given = SECURITY_ATTRIBUTES {
        nLength: size_of::<SECURITY_ATTRIBUTES>() as u32,
        lpSecurityDescriptor: pointer.unwrap_or(ptr::null_mut()),
        bInheritHandle: 0,
    };
    // A link that is there is a name that is taken, and not one to create the target of.
    let flags = attributes & ATTRIBUTES | FILE_FLAG_OPEN_REPARSE_POINT;
    // SAFETY: `path` ends in a zero. `given` has its own size, and its descriptor is null or points
    // to `descriptor`, which is aligned, stays there until the end of the function and, as
    // `for_new_file` makes it, has no offset or size that leads out of it.
    let handle = unsafe {
        CreateFileW(
            path.as_ptr(),
            GENERIC_WRITE,
            0,
            &given,
            CREATE_NEW,
            flags,
            ptr::null_mut(),
        )
    };
    if handle == INVALID_HANDLE_VALUE {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: the call gave this handle, which is open, and nothing else has it to close it.
    Ok(unsafe { File::from_raw_handle(handle) })
}

/// Gives the access list of `security` to a file that was opened with `WRITE_DAC`, as it is, with the
/// marks of what came from the folder. The owner, the group and the labels stay.
pub fn give_access(file: &File, security: &Security) -> io::Result<()> {
    let descriptor = aligned(&security.for_access_alone());
    // Microsoft asks for SetSecurityInfo here, but that one works out the entries of the folder again
    // from what the folder has now, which can let in people that the list doesn't. This one keeps the
    // list as it comes.
    // SAFETY: the handle is open. `descriptor` is aligned, stays there during the call, which only
    // reads it, and, as `for_access_alone` makes it, has no offset or size that leads out of it.
    check(unsafe {
        SetKernelObjectSecurity(
            file.as_raw_handle(),
            DACL_SECURITY_INFORMATION,
            descriptor.as_ptr().cast_mut().cast(),
        )
    })
}

/// Which file is open. Two handles of one file give the same.
pub fn identity(file: &File) -> io::Result<Identity> {
    let mut found = FILE_ID_INFO::default();
    let size = size_of::<FILE_ID_INFO>() as u32;
    // SAFETY: the handle is open, and `found` is the structure that this class of the call fills, with
    // its own size.
    let done = check(unsafe {
        GetFileInformationByHandleEx(
            file.as_raw_handle(),
            FileIdInfo,
            (&raw mut found).cast(),
            size,
        )
    });
    if done.is_ok() {
        return Ok(Identity {
            volume: found.VolumeSerialNumber,
            file: Number::Long(found.FileId.Identifier),
        });
    }
    // Not every file system has the long number, and every one answers this.
    let mut found = BY_HANDLE_FILE_INFORMATION::default();
    // SAFETY: the handle is open, and `found` is the structure that the call fills.
    check(unsafe { GetFileInformationByHandle(file.as_raw_handle(), &mut found) })?;
    Ok(Identity {
        volume: found.dwVolumeSerialNumber.into(),
        file: Number::Short(found.nFileIndexHigh, found.nFileIndexLow),
    })
}

/// Renames a file to a name of the same volume that is free. One that is taken is refused.
pub fn move_new(from: &Path, to: &Path) -> io::Result<()> {
    let [from, to] = [wide(from)?, wide(to)?];
    // SAFETY: both paths end in a zero.
    check(unsafe { MoveFileExW(from.as_ptr(), to.as_ptr(), 0) })
}

/// Puts `new` in the place of `old`, which gets the name `backup`. The new file gets the access list
/// and the named streams of the old one, and a failure to give them is an error.
///
/// It isn't atomic, so an error can leave the old file under the name `backup`. A file that has that
/// name is lost.
pub fn replace(old: &Path, new: &Path, backup: &Path) -> io::Result<()> {
    let [old, new, backup] = [wide(old)?, wide(new)?, wide(backup)?];
    // SAFETY: the three paths end in a zero, and the two pointers that are reserved are null.
    check(unsafe {
        ReplaceFileW(
            old.as_ptr(),
            new.as_ptr(),
            backup.as_ptr(),
            0,
            ptr::null(),
            ptr::null(),
        )
    })
}

/// The error of the last call, if it failed. Nothing may come between them.
fn check(done: BOOL) -> io::Result<()> {
    if done == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn is(error: &io::Error, code: u32) -> bool {
    error.raw_os_error() == Some(code as i32)
}

/// A path as the calls take it, with a zero at the end and none before it, which would cut it.
fn wide(path: &Path) -> io::Result<Vec<u16>> {
    let mut path: Vec<_> = path.as_os_str().encode_wide().collect();
    if path.contains(&0) {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    path.push(0);
    Ok(path)
}

/// The bytes at the alignment of a pointer, with zeros after them.
fn aligned(bytes: &[u8]) -> Vec<u64> {
    let words = bytes.chunks(size_of::<u64>()).map(|bytes| {
        let mut word = [0; size_of::<u64>()];
        word.iter_mut()
            .zip(bytes)
            .for_each(|(to, from)| *to = *from);
        u64::from_ne_bytes(word)
    });
    words.collect()
}

#[cfg(test)]
mod tests {
    use std::fs::{self, OpenOptions};
    use std::io::Write;
    use std::os::windows::fs::{OpenOptionsExt, symlink_file};
    use std::path::PathBuf;
    use std::process::Command;

    use super::*;
    use crate::descriptor::tests::{EVERYONE, SYSTEM, descriptor, entry, list, low_label};

    /// A folder that lets everyone read each file made in it, and which is removed at the end.
    struct Folder(PathBuf);

    impl Folder {
        fn new(test: &str) -> Self {
            let name = format!("win-security-{}-{test}", std::process::id());
            let path = std::env::temp_dir().join(name);
            fs::create_dir_all(&path).unwrap();
            let mut command = Command::new("icacls");
            let done = command
                .arg(&path)
                .args(["/grant", "*S-1-1-0:(OI)(CI)(R)"])
                .output()
                .unwrap();
            assert!(done.status.success(), "icacls failed: {done:?}");
            Self(path)
        }

        fn file(&self, name: &str) -> PathBuf {
            let path = self.0.join(name);
            fs::write(&path, name).unwrap();
            path
        }
    }

    impl Drop for Folder {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn open(path: &Path) -> File {
        File::open(path).unwrap()
    }

    fn security_of(file: &File) -> Security {
        let found = security(file).unwrap();
        found.unwrap_or_else(|| unreachable!("the folder of the tests has no security"))
    }

    /// Creates a file with a descriptor and checks that it got it.
    fn check_is_given(folder: &Folder, name: &str, bytes: &[u8]) {
        let asked = Security::parse(bytes).unwrap();
        let file = create_new(&folder.0.join(name), Some(&asked), 0).unwrap();
        let got = security_of(&file);
        let [asked, got] = [asked, got].map(|security| format!("{security:?}"));
        // The owner and the group are the ones of whoever runs this, since none was asked for.
        let access = |text: &str| text[text.find("access").unwrap()..].to_owned();
        assert_eq!(access(&got), access(&asked), "{name}");
    }

    #[test]
    fn a_file_is_created_with_what_was_asked_and_nothing_of_the_folder() {
        const PROTECTED: u16 = 0x1000;
        const LISTS: u16 = 0x14;
        let folder = Folder::new("given");
        let plain = format!("{:?}", security_of(&open(&folder.file("plain"))));
        assert!(plain.contains("S-1-1-0"), "the folder gives {plain}");
        let system = list(&[entry(0, 0, 0x1F_01FF, SYSTEM)]);
        let empty = list(&[]);
        let label = list(&[low_label(0)]);
        // More than fits in the first buffer.
        let long = list(&vec![entry(0, 0, 0x12_0089, EVERYONE); 100]);
        for (name, labels, access) in [
            ("one", &[][..], &system[..]),
            ("empty", &[], &empty),
            ("none", &[], &[]),
            ("label", &label, &system),
            ("long", &[], &long),
        ] {
            let bytes = descriptor(LISTS | PROTECTED, [&[], &[], labels, access]);
            check_is_given(&folder, name, &bytes);
        }
    }

    #[test]
    fn a_file_is_created_as_closed_as_another_one() {
        let folder = Folder::new("closed");
        let old = security_of(&open(&folder.file("old")));
        let path = folder.0.join("new");
        let mut new = create_new(&path, Some(&old), 0x2).unwrap();
        let got = security_of(&new);
        assert!(got.is_as_closed_as(&old), "{got:?} for {old:?}");
        assert_ne!(got, old, "the entries of the folder are its own now");
        // 32 is ERROR_SHARING_VIOLATION.
        let other = File::open(&path).map(drop);
        assert_eq!(other.unwrap_err().raw_os_error(), Some(32));
        new.write_all(b"new").unwrap();
        drop(new);
        assert_eq!(fs::read(&path).unwrap(), b"new");
        // Nobody else can be made the owner without a privilege, and never without a word.
        let bytes = descriptor(4, [SYSTEM, &[], &[], &list(&[])]);
        let asked = Security::parse(&bytes).unwrap();
        match create_new(&folder.0.join("system"), Some(&asked), 0) {
            Ok(file) => assert!(security_of(&file).has_owner_of(&asked)),
            Err(error) => assert!(is(&error, 1307), "{error}"),
        }
    }

    /// The call marks nothing by itself and takes nothing from the folder.
    #[test]
    fn an_access_list_is_given_as_another_file_has_it() {
        const WRITE_DAC: u32 = 0x0004_0000;
        const READ_CONTROL: u32 = 0x0002_0000;
        let folder = Folder::new("exact");
        let mut failures = Vec::new();
        for (name, change) in [
            ("inherited", &[][..]),
            ("one more", &["/grant", "*S-1-1-0:(W)"]),
            ("its own", &["/inheritance:d"]),
        ] {
            let path = folder.file(name);
            if !change.is_empty() {
                let done = Command::new("icacls").arg(&path).args(change).output();
                let done = done.unwrap();
                assert!(done.status.success(), "icacls failed: {done:?}");
            }
            let old = security_of(&open(&path));
            let new = folder.0.join(format!("new {name}"));
            let created = security_of(&create_new(&new, Some(&old), 0).unwrap());
            let mut options = OpenOptions::new();
            let options = options.access_mode(READ_CONTROL | WRITE_DAC);
            let file = options.open(&new).unwrap();
            let given = give_access(&file, &old);
            let got = security_of(&file);
            if given.is_err() || got != old {
                failures.push(format!(
                    "{name}: {given:?}\n  old {old:?}\n  created {created:?}\n  given {got:?}"
                ));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
        // A handle without the right to do it changes nothing.
        let path = folder.file("refused");
        let file = open(&path);
        let before = security_of(&file);
        let error = give_access(&file, &before).unwrap_err();
        assert_eq!(error.raw_os_error(), Some(5));
    }

    #[test]
    fn a_name_that_is_taken_is_never_created() {
        let folder = Folder::new("taken");
        let taken = folder.file("taken");
        let (dangling, nothing) = (folder.0.join("dangling"), folder.0.join("nothing"));
        symlink_file(&nothing, &dangling).unwrap();
        for path in [&taken, &dangling] {
            let done = create_new(path, None, 0).map(drop);
            let kind = done.unwrap_err().kind();
            assert_eq!(kind, io::ErrorKind::AlreadyExists, "{}", path.display());
        }
        assert_eq!(fs::read(&taken).unwrap(), b"taken");
        assert!(!nothing.exists(), "the target of the link was created");
        // Without the check, this would be the file before the zero.
        let cut = folder.0.join("cut\0name");
        let done = create_new(&cut, None, 0).map(drop);
        assert_eq!(done.unwrap_err().kind(), io::ErrorKind::InvalidInput);
        assert!(!folder.0.join("cut").exists());
    }

    #[test]
    fn what_a_handle_may_not_ask_is_an_error_and_not_a_file_without_security() {
        const READ_ATTRIBUTES: u32 = 0x80;
        let folder = Folder::new("refused");
        let mut options = OpenOptions::new();
        let options = options.access_mode(READ_ATTRIBUTES);
        let file = options.open(folder.file("file")).unwrap();
        // 5 is ERROR_ACCESS_DENIED.
        assert_eq!(security(&file).unwrap_err().raw_os_error(), Some(5));
        for (code, is_none) in [(1, true), (50, true), (5, false), (6, false), (122, false)] {
            let error = io::Error::from_raw_os_error(code);
            assert_eq!(has_no_security(&error), is_none, "{error}");
        }
    }

    #[test]
    fn a_file_is_the_same_under_each_of_its_names() {
        let folder = Folder::new("same");
        let (one, other) = (folder.file("one"), folder.file("other"));
        let linked = folder.0.join("linked");
        fs::hard_link(&one, &linked).unwrap();
        let [one, other, linked] = [one, other, linked].map(|path| identity(&open(&path)).unwrap());
        assert_eq!(one, linked);
        assert_ne!(one, other);
    }

    #[test]
    fn a_file_is_moved_only_to_a_free_name_and_replaced_only_by_one_that_exists() {
        let folder = Folder::new("moved");
        let (from, to) = (folder.file("from"), folder.file("to"));
        let (nothing, backup) = (folder.0.join("nothing"), folder.0.join("backup"));
        let taken = move_new(&from, &to).unwrap_err();
        assert_eq!(taken.kind(), io::ErrorKind::AlreadyExists);
        let missing = replace(&to, &nothing, &backup).unwrap_err();
        assert_eq!(missing.kind(), io::ErrorKind::NotFound, "{missing}");
        assert_eq!(fs::read(&to).unwrap(), b"to");
        assert!(!backup.exists());

        replace(&to, &from, &backup).unwrap();
        assert_eq!(fs::read(&to).unwrap(), b"from");
        assert_eq!(fs::read(&backup).unwrap(), b"to");
        move_new(&backup, &nothing).unwrap();
        assert_eq!(fs::read(&nothing).unwrap(), b"to");
        assert!(!backup.exists() && !from.exists());
    }
}
