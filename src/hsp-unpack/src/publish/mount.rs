//! Whether the file system of a folder shows what a file there has, so that a new one can keep it.
//!
//! Linux and macOS don't show the owner, the lists or the attributes that a file has on Windows or
//! behind some other mounts, and a replacement would lose them without a sign of it.

use std::ffi::CStr;
use std::io;
use std::os::fd::{AsFd, BorrowedFd};

use rustix::io::Errno;

/// The file systems that never show all of it.
const UNTOLD: [&str; 8] = [
    "cifs", "smb3", "smbfs", "ntfs", "ntfs3", "fuseblk", "drvfs", "vboxsf",
];

const UNTOLD_ON_MAC: [&str; 4] = ["smbfs", "nfs", "macfuse", "osxfuse"];

/// What tells whether a mount shows it.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Told {
    Never,
    /// The server shows the ACL of a file, which not each one of NFS does.
    WithAcl,
    /// It has extended attributes. Anything can be behind it, and one without them, such as sshfs,
    /// doesn't say that there are some.
    WithAttributes,
    Always,
}

/// The file system that is mounted where a folder is.
#[derive(Clone, Debug, PartialEq)]
pub struct Mount {
    kind: String,
    source: String,
    options: String,
}

impl Mount {
    /// The one that a folder is on, or None where the system doesn't tell, as Linux without /proc.
    /// It is found by its number, since the device of a subvolume of btrfs is in no line.
    #[cfg(target_os = "linux")]
    pub fn of(folder: BorrowedFd<'_>) -> Option<Self> {
        use std::os::fd::AsRawFd;
        let info = format!("/proc/self/fdinfo/{}", folder.as_raw_fd());
        let info = std::fs::read_to_string(info).ok()?;
        let number = info.lines().find_map(|line| line.strip_prefix("mnt_id:"))?;
        let mounts = std::fs::read("/proc/self/mountinfo").ok()?;
        Self::find(&String::from_utf8_lossy(&mounts), number.trim())
    }

    #[cfg(target_vendor = "apple")]
    pub fn of(folder: BorrowedFd<'_>) -> Option<Self> {
        let found = rustix::fs::fstatfs(folder).ok()?;
        let name = found.f_fstypename.iter().take_while(|byte| **byte != 0);
        Some(Self {
            kind: name.map(|byte| char::from(byte.cast_unsigned())).collect(),
            source: String::new(),
            options: String::new(),
        })
    }

    /// A mount of `/proc/self/mountinfo` by its number.
    #[cfg(any(target_os = "linux", test))]
    pub fn find(mountinfo: &str, number: &str) -> Option<Self> {
        mountinfo.lines().find_map(|line| {
            // A space in a path is written as \040.
            let (place, mounted) = line.split_once(" - ")?;
            let mut mounted = mounted.splitn(3, ' ').map(str::to_owned);
            (place.split(' ').next() == Some(number)).then_some(Self {
                kind: mounted.next()?,
                source: mounted.next()?,
                options: mounted.next()?,
            })
        })
    }

    fn told(&self, is_mac: bool) -> Told {
        let kind = self.kind.as_str();
        if is_mac {
            return match UNTOLD_ON_MAC.contains(&kind) {
                true => Told::Never,
                false => Told::Always,
            };
        }
        // WSL has the drives of Windows on these two.
        let passes_on = ["9p", "virtiofs"].contains(&kind);
        let is_drive = self.source.contains("drvfs") || self.options.contains("drvfs");
        if UNTOLD.contains(&kind) || passes_on && is_drive {
            Told::Never
        } else if ["nfs", "nfs4"].contains(&kind) {
            Told::WithAcl
        } else if passes_on || kind.split('.').next() == Some("fuse") {
            Told::WithAttributes
        } else {
            Told::Always
        }
    }
}

/// Fails on an old file that can have something which the system doesn't show.
pub fn check_is_told(mount: Option<&Mount>, file: impl AsFd) -> io::Result<()> {
    let file = file.as_fd();
    let is_told = match mount.map(|mount| mount.told(cfg!(target_vendor = "apple"))) {
        None | Some(Told::Never) => false,
        Some(Told::WithAcl) => lists_acl(file)? || has(file, c"system.posix_acl_access")?,
        Some(Told::WithAttributes) => is_supported(rustix::fs::flistxattr_query(file))?,
        Some(Told::Always) => true,
    };
    if is_told {
        return Ok(());
    }
    let place = match mount {
        Some(mount) => format!("as on a mount of the type {}", mount.kind.escape_debug()),
        None => "since the system doesn't tell what is mounted there".to_owned(),
    };
    Err(io::Error::other(format!(
        "this folder doesn't tell whether the old one has an owner, access lists, audit entries or \
         attributes that a new file can't keep, {place}, so the old one stays. Extract into another \
         folder"
    )))
}

/// Whether NFS 4 lists an ACL.
fn lists_acl(file: BorrowedFd<'_>) -> io::Result<bool> {
    let names = super::system::attribute_names(file)?;
    Ok(names
        .split(|byte| *byte == 0)
        .any(|name| name == b"system.nfs4_acl"))
}

/// Whether the file system knows an attribute, also when the file doesn't have it.
fn has(file: BorrowedFd<'_>, name: &CStr) -> io::Result<bool> {
    is_supported(rustix::fs::fgetxattr_query(file, name))
}

fn is_supported(answer: Result<usize, Errno>) -> io::Result<bool> {
    match answer {
        Ok(_) | Err(Errno::NODATA) => Ok(true),
        Err(Errno::NOTSUP | Errno::NOSYS) => Ok(false),
        Err(error) => Err(error.into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mount(kind: &str, source: &str, options: &str) -> Mount {
        let [kind, source, options] = [kind, source, options].map(str::to_owned);
        Mount {
            kind,
            source,
            options,
        }
    }

    #[test]
    fn a_mount_is_found_by_its_number() {
        let text = "22 1 0:27 / / rw,relatime shared:1 - btrfs /dev/sda2 rw,subvol=/@\n\
                    222 22 0:59 / /mnt/a\\040-\\040b rw shared:410 master:2 - cifs //server/share rw,vers=3.1.1\n\
                    31 22 0:60 / /mnt/c rw - 9p C:\\134 rw,aname=drvfs;path=C:\\;uid=0\n\
                    32 22 0:61 / /mnt/d rw - fuse.sshfs  rw\n\
                    a line of something else\n";
        let cases = [
            ("22", mount("btrfs", "/dev/sda2", "rw,subvol=/@")),
            ("222", mount("cifs", "//server/share", "rw,vers=3.1.1")),
            (
                "31",
                mount("9p", "C:\\134", "rw,aname=drvfs;path=C:\\;uid=0"),
            ),
            ("32", mount("fuse.sshfs", "", "rw")),
        ];
        for (number, found) in cases {
            assert_eq!(Mount::find(text, number), Some(found));
        }
        for number in ["2", "59", "a", ""] {
            assert_eq!(Mount::find(text, number), None, "{number}");
        }
    }

    #[test]
    fn what_a_mount_tells_depends_on_its_type() {
        for kind in UNTOLD {
            assert_eq!(mount(kind, "x", "rw").told(false), Told::Never, "{kind}");
        }
        let drive = mount("9p", "C:\\134", "rw,aname=drvfs;path=C:\\");
        assert_eq!(drive.told(false), Told::Never);
        assert_eq!(mount("virtiofs", "drvfsaC", "rw").told(false), Told::Never);
        for kind in ["fuse", "fuse.sshfs", "fuse.mergerfs", "9p", "virtiofs"] {
            assert_eq!(
                mount(kind, "x", "rw").told(false),
                Told::WithAttributes,
                "{kind}"
            );
        }
        for kind in ["nfs", "nfs4"] {
            assert_eq!(mount(kind, "x", "rw").told(false), Told::WithAcl, "{kind}");
        }
        for kind in [
            "ext4", "btrfs", "xfs", "tmpfs", "overlay", "vfat", "exfat", "zfs",
        ] {
            assert_eq!(mount(kind, "x", "rw").told(false), Told::Always, "{kind}");
        }
        for kind in UNTOLD_ON_MAC {
            assert_eq!(mount(kind, "", "").told(true), Told::Never, "{kind}");
        }
        for kind in ["apfs", "hfs", "msdos"] {
            assert_eq!(mount(kind, "", "").told(true), Told::Always, "{kind}");
        }
    }

    #[test]
    fn an_answer_that_fails_is_not_one() {
        assert!(is_supported(Ok(0)).unwrap());
        assert!(is_supported(Err(Errno::NODATA)).unwrap());
        assert!(!is_supported(Err(Errno::NOTSUP)).unwrap());
        assert!(!is_supported(Err(Errno::NOSYS)).unwrap());
        assert!(is_supported(Err(Errno::IO)).is_err());
    }

    /// A file of /proc has no ACL and lists no attribute, as one of a server that shows none.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_file_is_asked_what_its_mount_leaves_open() {
        let file = std::fs::File::open("/proc/self/status").unwrap();
        let check = |kind| check_is_told(Some(&mount(kind, "x", "rw")), &file);
        check("ext4").unwrap();
        check("fuse.mergerfs").unwrap();
        let message = check("nfs").unwrap_err().to_string();
        assert!(
            message.contains("as on a mount of the type nfs, so"),
            "{message}"
        );
        assert!(check("cifs").is_err());
        let message = check_is_told(None, &file).unwrap_err().to_string();
        assert!(
            message.contains("doesn't tell what is mounted there"),
            "{message}"
        );
    }
}
