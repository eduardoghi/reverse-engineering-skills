//! Each `unsafe` block is one call. A handle comes from a `&File`, so it is open during the call, and
//! the memory that a call reads or writes is a variable of the function that makes it. No function
//! keeps a pointer after it returns.

use std::fs::File;
use std::io;
use std::mem::{offset_of, size_of};
use std::os::windows::ffi::OsStrExt;
use std::os::windows::io::{AsRawHandle, FromRawHandle};
use std::path::Path;
use std::ptr;

use windows_sys::Win32::Foundation::{
    ERROR_HANDLE_EOF, ERROR_INSUFFICIENT_BUFFER, ERROR_INVALID_FUNCTION, ERROR_INVALID_PARAMETER,
    ERROR_MORE_DATA, ERROR_NOT_SUPPORTED, GENERIC_READ, GENERIC_WRITE, INVALID_HANDLE_VALUE,
};
use windows_sys::Win32::Security::{
    ATTRIBUTE_SECURITY_INFORMATION, DACL_SECURITY_INFORMATION, GROUP_SECURITY_INFORMATION,
    GetKernelObjectSecurity, LABEL_SECURITY_INFORMATION, OWNER_SECURITY_INFORMATION,
    SCOPE_SECURITY_INFORMATION, SECURITY_ATTRIBUTES, SetKernelObjectSecurity,
};
use windows_sys::Win32::Storage::FileSystem::{
    BY_HANDLE_FILE_INFORMATION, COMPRESSION_FORMAT_DEFAULT, COMPRESSION_FORMAT_NONE, CREATE_NEW,
    CreateFileW, DELETE, FILE_BASIC_INFO, FILE_FLAG_DELETE_ON_CLOSE, FILE_FLAG_OPEN_REPARSE_POINT,
    FILE_ID_INFO, FILE_INFO_BY_HANDLE_CLASS, FILE_RENAME_INFO, FileBasicInfo, FileDispositionInfo,
    FileIdInfo, FileRenameInfo, FileRenameInfoEx, FileStreamInfo, GetFileInformationByHandle,
    GetFileInformationByHandleEx, SetFileInformationByHandle, WRITE_DAC,
};
use windows_sys::Win32::System::IO::DeviceIoControl;
use windows_sys::Win32::System::Ioctl::{
    FILESYSTEM_STATISTICS_TYPE_EXFAT, FILESYSTEM_STATISTICS_TYPE_FAT,
    FSCTL_FILESYSTEM_GET_STATISTICS, FSCTL_QUERY_ON_DISK_VOLUME_INFO, FSCTL_SET_COMPRESSION,
};
use windows_sys::core::BOOL;

use crate::{Security, Stream, descriptor::of_a_label, streams as list};

/// What `READ_CONTROL` lets a program read. The rest of the SACL takes a privilege.
const READABLE: u32 = OWNER_SECURITY_INFORMATION
    | GROUP_SECURITY_INFORMATION
    | DACL_SECURITY_INFORMATION
    | LABEL_SECURITY_INFORMATION
    | ATTRIBUTE_SECURITY_INFORMATION
    | SCOPE_SECURITY_INFORMATION;
/// More than two lists of 64 KiB, the most that one can have, and two SIDs.
const LARGEST: u32 = 1 << 18;
/// The most that is read of the names of the streams of a file.
const LARGEST_LIST: usize = 1 << 24;
/// `FILE_RENAME_FLAG_REPLACE_IF_EXISTS` and `FILE_RENAME_FLAG_POSIX_SEMANTICS`, which the declarations
/// for programs don't have.
const REPLACE: u32 = 0x1;
const POSIX: u32 = 0x2;
/// The attributes of a file, in what `CreateFileW` takes together with its own flags.
const ATTRIBUTES: u32 = 0x7FFF;
/// The attributes that a program can set in a file that is there. The others, as the one of a
/// compressed file, change in their own ways.
const SETTABLE: u32 = 0x3127;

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
    ask_security(file, READABLE)
}

/// Whether who can't read an entry of a SACL is told that the list is there, as for an audit entry. Without that, a
/// file that shows no list may still have audit entries, as on a Samba server.
///
/// What tells is a file with an integrity label, which takes no privilege to give, when all but the label is
/// asked. A descriptor has one list for the label and the audit entries (MS-DTYP, 2.4.6), so whoever then gives an
/// empty one is taken to give it for the audit entries too. The file is made at `path`, where there is none, and
/// goes away.
pub fn tells_of_hidden_entries(path: &Path) -> io::Result<bool> {
    let rights = GENERIC_READ | GENERIC_WRITE | DELETE;
    let file = create(path, Some(&of_a_label()), rights, FILE_FLAG_DELETE_ON_CLOSE)?;
    let found = ask_security(&file, READABLE & !LABEL_SECURITY_INFORMATION)?;
    Ok(found.is_some_and(|found| found.is_only_told_of()))
}

/// Whether a file is on FAT or exFAT, which have no security at all, as the file system itself tells.
pub fn is_on_fat(file: &File) -> bool {
    // The statistics of each processor, all of which start with the kind of the file system.
    let mut found = vec![0_u64; 1 << 13];
    match control(file, FSCTL_FILESYSTEM_GET_STATISTICS, &[], &mut found) {
        Err(error) if !is(&error, ERROR_MORE_DATA) => false,
        // There are more processors than room, and what fits is there.
        _ => found.first().is_some_and(|first| {
            let [low, high, ..] = first.to_ne_bytes();
            let kind = u16::from_ne_bytes([low, high]);
            kind == FILESYSTEM_STATISTICS_TYPE_FAT || kind == FILESYSTEM_STATISTICS_TYPE_EXFAT
        }),
    }
}

/// Whether the file system that holds a file answers as UDF, which has no security either. On a share it
/// is the server that answers.
pub fn is_on_udf(file: &File) -> bool {
    let mut found = vec![0_u64; 1 << 9];
    control(file, FSCTL_QUERY_ON_DISK_VOLUME_INFO, &[], &mut found).is_ok()
}

fn ask_security(file: &File, asked: u32) -> io::Result<Option<Security>> {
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
                asked,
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

/// Whether an error is one of those that a file system gives when it knows nothing about access.
pub fn has_no_security(error: &io::Error) -> bool {
    is(error, ERROR_INVALID_FUNCTION) || is(error, ERROR_NOT_SUPPORTED)
}

/// Creates a file that isn't there, to be written, renamed and discarded, and shares it with nobody.
/// With `security`, it has that owner and that access from the start, gets no access from the folder,
/// and can take another access list, unless an entry of its own denies that. `attributes` are the ones
/// of the file. NTFS lets others read a file whose list doesn't let its creator write it, however it
/// is shared.
///
/// It may still not get them, as on a file system without them, so what it got has to be read back.
/// Windows also takes only some attributes here, and `set_attributes` gives the others.
pub fn create_new(path: &Path, security: Option<&Security>, attributes: u32) -> io::Result<File> {
    // Windows grants what is asked for in the call that creates a file even when its access list
    // doesn't allow it, so nothing has to be opened again later. It can leave `WRITE_DAC` out when an
    // entry of the list denies it, as where another one is for OWNER RIGHTS, without which the owner
    // of a file can change its list all the same.
    let rights = GENERIC_READ | GENERIC_WRITE | DELETE;
    let rights = rights | if security.is_some() { WRITE_DAC } else { 0 };
    let descriptor = security.map(Security::for_new_file);
    create(path, descriptor.as_deref(), rights, attributes & ATTRIBUTES)
}

/// Creates a file that isn't there and shares it with nobody. `descriptor` is one that `descriptor`, the
/// module, wrote, whose offsets and sizes don't lead out of it. `flags` also has the attributes.
fn create(path: &Path, descriptor: Option<&[u8]>, rights: u32, flags: u32) -> io::Result<File> {
    let path = wide(path)?;
    let mut descriptor = descriptor.map(aligned);
    let pointer = descriptor.as_mut().map(|words| words.as_mut_ptr().cast());
    let given = SECURITY_ATTRIBUTES {
        nLength: size_of::<SECURITY_ATTRIBUTES>() as u32,
        lpSecurityDescriptor: pointer.unwrap_or(ptr::null_mut()),
        bInheritHandle: 0,
    };
    // A link that is there is a name that is taken, and not one to create the target of.
    let flags = flags | FILE_FLAG_OPEN_REPARSE_POINT;
    // SAFETY: `path` ends in a zero. `given` has its own size, and its descriptor is null or points
    // to `descriptor`, which is aligned, stays there until the end of the function and, as
    // `for_new_file` and `of_a_label` make it, has no offset or size that leads out of it.
    let handle = unsafe {
        CreateFileW(
            path.as_ptr(),
            rights,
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

/// Gives the access list of `security` to a file that `create_new` made with one, as it is, with the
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
    let long = ask(file, FileIdInfo, size_of::<FILE_ID_INFO>()).ok();
    if let Some(long) = long.as_ref().and_then(|bytes| {
        Some(Identity {
            volume: u64::from_ne_bytes(*bytes.first_chunk()?),
            file: Number::Long(
                *bytes
                    .get(offset_of!(FILE_ID_INFO, FileId)..)?
                    .first_chunk()?,
            ),
        })
    }) {
        return Ok(long);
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

/// The streams of a file that have a name, in order. A file system without them has none.
pub fn streams(file: &File) -> io::Result<Vec<Stream>> {
    let mut size = 1 << 12;
    loop {
        match ask(file, FileStreamInfo, size) {
            Ok(bytes) => {
                let found = list::parse(&bytes);
                return found.ok_or_else(|| {
                    io::Error::other("Windows gave a list of streams that isn't understood")
                });
            }
            Err(error) if is(&error, ERROR_MORE_DATA) && size < LARGEST_LIST => size *= 4,
            Err(error) if is(&error, ERROR_HANDLE_EOF) || is_not_supported(&error) => {
                return Ok(Vec::new());
            }
            Err(error) => return Err(error),
        }
    }
}

/// What Windows tells about an open file for a class of information, in up to `size` bytes. The ones
/// that it doesn't fill are zero.
fn ask(file: &File, class: FILE_INFO_BY_HANDLE_CLASS, size: usize) -> io::Result<Vec<u8>> {
    // Aligned for every structure that is asked for.
    let mut buffer = vec![0_u64; size.div_ceil(size_of::<u64>())];
    let size = size_of_val(buffer.as_slice()) as u32;
    // SAFETY: the handle is open. `buffer` can be written for the `size` bytes that the call is told,
    // and is aligned to 8 bytes, which is the most that a class asks for.
    check(unsafe {
        GetFileInformationByHandleEx(
            file.as_raw_handle(),
            class,
            buffer.as_mut_ptr().cast(),
            size,
        )
    })?;
    Ok(buffer.into_iter().flat_map(u64::to_ne_bytes).collect())
}

/// What `rename` does about a file that has the name already.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Over {
    /// It stays, and the renaming fails.
    Nothing,
    /// It is replaced, unless someone has it open. Every file system knows this one.
    Closed,
    /// It is replaced, and who has it open keeps it. Windows 10 1607 brought this one, and only some
    /// file systems know it. `is_not_supported` tells the error of the others.
    Open,
}

/// Gives a file that `create_new` made another name on its volume, while it is open. `to` is a full
/// path. The file keeps its owner, its access list and all the rest, and isn't open to anyone else
/// meanwhile. A link that has the name is replaced and not followed.
pub fn rename(file: &File, to: &Path, over: Over) -> io::Result<()> {
    let (class, flags) = match over {
        Over::Nothing => (FileRenameInfo, 0),
        // The other class has a boolean at the same place, for which this is true.
        Over::Closed => (FileRenameInfo, REPLACE),
        Over::Open => (FileRenameInfoEx, REPLACE | POSIX),
    };
    let to: Vec<_> = wide(to)?.into_iter().flat_map(u16::to_ne_bytes).collect();
    // The number of bytes of the name is told without the zero at its end.
    let size = (to.len() - size_of::<u16>()) as u32;
    // The folder of the name stays null, since the path has it.
    let mut bytes = vec![0; offset_of!(FILE_RENAME_INFO, FileName)];
    put(&mut bytes, offset_of!(FILE_RENAME_INFO, Anonymous), flags);
    put(
        &mut bytes,
        offset_of!(FILE_RENAME_INFO, FileNameLength),
        size,
    );
    bytes.extend(to);
    // The documentation asks for the size of the structure, which has room for more than its name
    // field, and of the name.
    bytes.resize(size_of::<FILE_RENAME_INFO>() + size as usize, 0);
    tell(file, class, &bytes)
}

/// Marks a file that `create_new` made, so that it goes away when it is closed, whatever its name is
/// then.
pub fn discard(file: &File) -> io::Result<()> {
    // FILE_DISPOSITION_INFO has only a boolean.
    tell(file, FileDispositionInfo, &[1])
}

/// Sets these attributes in a file that `create_new` made, and clears the others that can be set. The
/// ones that can't stay as they are.
pub fn set_attributes(file: &File, attributes: u32) -> io::Result<()> {
    // Windows leaves the times that are zero here as they are.
    let mut bytes = vec![0; size_of::<FILE_BASIC_INFO>()];
    let at = offset_of!(FILE_BASIC_INFO, FileAttributes);
    put(&mut bytes, at, attributes & SETTABLE);
    tell(file, FileBasicInfo, &bytes)
}

/// Changes something about an open file. `bytes` are the structure of the class.
fn tell(file: &File, class: FILE_INFO_BY_HANDLE_CLASS, bytes: &[u8]) -> io::Result<()> {
    let words = aligned(bytes);
    // SAFETY: the handle is open. `words` is aligned to 8 bytes, stays there during the call, which
    // only reads it, and has at least the bytes that the call is told. The callers give the
    // structure of the class, and the size of the name in `rename` doesn't lead out of it.
    check(unsafe {
        SetFileInformationByHandle(
            file.as_raw_handle(),
            class,
            words.as_ptr().cast(),
            bytes.len() as u32,
        )
    })
}

fn put(bytes: &mut [u8], at: usize, value: u32) {
    let place = bytes.iter_mut().skip(at);
    place
        .zip(value.to_ne_bytes())
        .for_each(|(to, from)| *to = from);
}

/// Turns the compression of a file that `create_new` made on or off.
pub fn compress(file: &File, is_compressed: bool) -> io::Result<()> {
    let format = if is_compressed {
        COMPRESSION_FORMAT_DEFAULT
    } else {
        COMPRESSION_FORMAT_NONE
    };
    control(file, FSCTL_SET_COMPRESSION, &format.to_ne_bytes(), &mut [])
}

/// Asks the file system of an open file for what `code` stands for, with `given` and with room for
/// what it answers.
fn control(file: &File, code: u32, given: &[u8], found: &mut [u64]) -> io::Result<()> {
    let words = aligned(given);
    let mut returned = 0;
    // SAFETY: the handle is open and wasn't opened for overlapped calls, so the last pointer can be
    // null. `words` is aligned to 8 bytes, which is the most that a structure asks for, and has at least
    // the bytes that the call is told to read. `found` can be written for the size that it is told, and
    // `returned` too. All of them stay there during the call.
    check(unsafe {
        DeviceIoControl(
            file.as_raw_handle(),
            code,
            words.as_ptr().cast(),
            given.len() as u32,
            found.as_mut_ptr().cast(),
            size_of_val(found) as u32,
            &mut returned,
            ptr::null_mut(),
        )
    })
}

/// Whether an error says that the file system or the version of Windows doesn't have what was asked.
pub fn is_not_supported(error: &io::Error) -> bool {
    has_no_security(error) || is(error, ERROR_INVALID_PARAMETER)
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
    use std::io::{Read, Write};
    use std::os::windows::fs::{MetadataExt, OpenOptionsExt, symlink_file};
    use std::path::PathBuf;
    use std::process::Command;

    use super::*;
    use crate::descriptor::tests::{EVERYONE, SYSTEM, descriptor, entry, list};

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
    fn a_question_that_fails_does_not_tell_a_file_system() {
        // A device knows neither of the questions, as a server of Samba.
        let device = OpenOptions::new().read(true).open("NUL").unwrap();
        assert!(!is_on_fat(&device));
        assert!(!is_on_udf(&device));
        let folder = Folder::new("kind");
        let file = fs::File::open(folder.file("name")).unwrap();
        assert!(!is_on_fat(&file));
        assert!(!is_on_udf(&file));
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
        // More than fits in the first buffer. Each one is of another SID, since Windows gives equal
        // entries once.
        let other = |number: u8| {
            let sid = [1, 1, 0, 0, 0, 0, 0, 5, number, 1, 0, 0];
            entry(0, 0, 0x12_0089, &sid)
        };
        let long = list(&(0..100).map(other).collect::<Vec<_>>());
        for (name, access) in [
            ("one", &system[..]),
            ("empty", &empty),
            ("none", &[]),
            ("long", &long),
        ] {
            let bytes = descriptor(LISTS | PROTECTED, [&[], &[], &[], access]);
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

    /// The call marks nothing by itself and takes nothing from the folder, and so does a renaming, in
    /// both ways to do it.
    #[test]
    fn an_access_list_is_given_as_another_file_has_it() {
        let folder = Folder::new("exact");
        let mut failures = Vec::new();
        let olds = [
            ("inherited", &[][..]),
            ("one more", &["/grant", "*S-1-1-0:(W)"]),
            ("its own", &["/inheritance:d"]),
            ("repeated", &[]),
        ];
        for (name, change) in olds {
            let path = folder.file(name);
            if !change.is_empty() {
                let done = Command::new("icacls").arg(&path).args(change).output();
                let done = done.unwrap();
                assert!(done.status.success(), "icacls failed: {done:?}");
            }
            if name == "repeated" {
                // Windows keeps equal entries once, both here and when it creates a file, so no old file
                // brings more of them.
                let all = entry(0, 0, 0x1F_01FF, EVERYONE);
                let access = list(&[all.clone(), entry(0, 0, 0x1F_01FF, SYSTEM), all]);
                let bytes = descriptor(4, [&[], &[], &[], &access]);
                let asked = Security::parse(&bytes).unwrap();
                fs::remove_file(&path).unwrap();
                let file = create_new(&path, Some(&asked), 0).unwrap();
                give_access(&file, &asked).unwrap();
                let got = format!("{:?}", security_of(&file));
                let expected = "[(0 0 1f01ff S-1-1-0)(0 0 1f01ff S-1-5-18)]";
                assert!(got.ends_with(&format!("access {expected}")), "{got}");
            }
            let old = security_of(&open(&path));
            for over in [Over::Closed, Over::Open] {
                let new = folder.0.join("new");
                let file = create_new(&new, Some(&old), 0).unwrap();
                let created = security_of(&file);
                let given = give_access(&file, &old);
                let got = security_of(&file);
                let renamed = rename(&file, &path, over);
                drop(file);
                let last = security_of(&open(&path));
                if given.is_err() || renamed.is_err() || got != old || last != old {
                    failures.push(format!(
                        "{name}, {over:?}: {given:?} and {renamed:?}\n  old {old:?}\n  created \
                         {created:?}\n  given {got:?}\n  renamed {last:?}"
                    ));
                }
                let _ = fs::remove_file(&new);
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
    fn a_list_shows_that_it_is_there_without_its_entries_and_leaves_no_file() {
        let folder = Folder::new("told");
        let path = folder.0.join("asked");
        assert!(tells_of_hidden_entries(&path).unwrap());
        assert!(!path.exists());
        // Another file stays as it is.
        let taken = folder.file("taken");
        let kind = tells_of_hidden_entries(&taken).unwrap_err().kind();
        assert_eq!(kind, io::ErrorKind::AlreadyExists);
        assert_eq!(fs::read(&taken).unwrap(), b"taken");
        // The tests run on NTFS or ReFS.
        assert!(!is_on_fat(&open(&taken)));
        // The label itself is there, and is what isn't asked for.
        let rights = GENERIC_READ | GENERIC_WRITE | DELETE;
        let file = create(&path, Some(&of_a_label()), rights, 0).unwrap();
        assert!(security_of(&file).has_labels());
        let hidden = ask_security(&file, READABLE & !LABEL_SECURITY_INFORMATION);
        let hidden = hidden.unwrap().unwrap();
        assert!(
            hidden.can_be_audited() && !hidden.has_labels(),
            "{hidden:?}"
        );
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
    fn a_file_is_renamed_while_it_is_open_to_nobody_else() {
        let folder = Folder::new("renamed");
        let (new, taken) = (folder.0.join("new"), folder.file("taken"));
        let mut file = create_new(&new, None, 0).unwrap();
        file.write_all(b"new").unwrap();
        let refused = rename(&file, &taken, Over::Nothing).unwrap_err();
        assert_eq!(refused.kind(), io::ErrorKind::AlreadyExists, "{refused}");
        assert_eq!(fs::read(&taken).unwrap(), b"taken");

        // Who has the old file open keeps it.
        let mut old = open(&taken);
        rename(&file, &taken, Over::Open).unwrap();
        let mut text = String::new();
        old.read_to_string(&mut text).unwrap();
        assert_eq!(text, "taken");
        // 32 is ERROR_SHARING_VIOLATION.
        let other = File::open(&taken).map(drop).unwrap_err();
        assert_eq!(other.raw_os_error(), Some(32), "{other}");

        let free = folder.0.join("\u{1f600} free");
        rename(&file, &free, Over::Nothing).unwrap();
        rename(&file, &folder.file("closed"), Over::Closed).unwrap();
        drop(file);
        assert_eq!(fs::read(folder.0.join("closed")).unwrap(), b"new");
        assert!(!new.exists() && !taken.exists() && !free.exists());
    }

    #[test]
    fn a_file_that_is_discarded_goes_away_under_any_name() {
        let folder = Folder::new("discarded");
        let (one, other) = (folder.0.join("one"), folder.0.join("other"));
        let file = create_new(&one, None, 0).unwrap();
        rename(&file, &other, Over::Nothing).unwrap();
        fs::write(&one, "someone").unwrap();
        discard(&file).unwrap();
        drop(file);
        assert!(!other.exists(), "the file stayed");
        assert_eq!(fs::read(&one).unwrap(), b"someone");
    }

    #[test]
    fn the_streams_of_a_file_are_told_and_its_compression_is_set() {
        const COMPRESSED: u32 = 0x800;
        let folder = Folder::new("streams");
        let path = folder.0.join("file");
        let file = create_new(&path, None, 0).unwrap();
        assert_eq!(streams(&file).unwrap(), []);
        let named = |name: &str| format!("{}:{name}", path.display());
        fs::write(named("note"), "text").unwrap();
        // More than fits in the first buffer.
        let count = 60;
        for number in 0..count {
            fs::write(named(&format!("{number:0100}")), "").unwrap();
        }
        let found = streams(&file).unwrap();
        assert_eq!(found.len(), count + 1);
        let note = Stream {
            name: ":note:$DATA".encode_utf16().collect(),
            size: 4,
        };
        assert_eq!(found.last(), Some(&note));
        for is_compressed in [true, false] {
            compress(&file, is_compressed).unwrap();
            let attributes = file.metadata().unwrap().file_attributes();
            assert_eq!(attributes & COMPRESSED != 0, is_compressed);
        }
    }

    #[test]
    fn attributes_are_set_and_the_rest_of_the_file_stays() {
        const COMPRESSED: u32 = 0x800;
        let folder = Folder::new("attributes");
        let file = create_new(&folder.0.join("file"), None, 0x2).unwrap();
        compress(&file, true).unwrap();
        let before = file.metadata().unwrap();
        // Hidden, system and not content indexed.
        set_attributes(&file, before.file_attributes() | 0x2006).unwrap();
        let after = file.metadata().unwrap();
        let got = after.file_attributes();
        assert_eq!(got & (0x2006 | COMPRESSED), 0x2006 | COMPRESSED, "{got:#x}");
        assert_eq!(after.creation_time(), before.creation_time());
        assert_eq!(after.last_write_time(), before.last_write_time());
    }
}
