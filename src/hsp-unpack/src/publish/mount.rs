//! Whether the file system of a folder shows what a file there has, so that a new one can keep it.
//!
//! A replacement can only keep what the system shows. So a file is only replaced on a file system that
//! is known to show all of it, and not on one that isn't known, such as a share or a folder of another
//! system.

use std::ffi::CStr;
use std::io;
use std::os::fd::{AsFd, BorrowedFd};

use rustix::io::Errno;

/// These have no lists or attributes that they wouldn't show, or show those of the folder that they are
/// made of.
const SHOWN: [&str; 6] = ["tmpfs", "ramfs", "overlay", "vfat", "msdos", "exfat"];

/// These can keep an ACL or attributes that the options of the mount hide.
const DISKS: [&str; 8] = [
    "ext2", "ext3", "ext4", "btrfs", "xfs", "f2fs", "bcachefs", "zfs",
];
const HIDING: [&str; 2] = ["nouser_xattr", "noxattr"];

/// Not FAT and exFAT, where macOS keeps the attributes of a file in another one, `._NAME`. Nobody has
/// seen whether those of a replaced file are kept.
const SHOWN_ON_MAC: [&str; 2] = ["apfs", "hfs"];

/// `MNT_IGNORE_OWNERSHIP` of `sys/mount.h`, which `noowners` sets. macOS then doesn't show the owner
/// that the disk has.
#[cfg(any(target_vendor = "apple", test))]
const IGNORES_OWNERSHIP: u32 = 0x0020_0000;

/// What tells whether a mount shows it.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Told {
    Never,
    /// It shows an ACL.
    WithAcl,
    /// It shows the ACL, which NFS 4 has one of its own for, and the `user.*` attributes, which there is
    /// no way to ask for before 4.2.
    WithAclAndAttributes,
    Always,
}

impl Told {
    /// Whether it does for a file, by whether that one lists the ACL of NFS 4 and shows an attribute.
    fn holds(
        self,
        lists_acl: impl FnOnce() -> io::Result<bool>,
        shows: impl Fn(&CStr) -> io::Result<bool>,
    ) -> io::Result<bool> {
        let shows_acl = || shows(c"system.posix_acl_access");
        match self {
            Self::Never => Ok(false),
            Self::WithAcl => shows_acl(),
            Self::WithAclAndAttributes => {
                Ok((lists_acl()? || shows_acl()?) && shows(c"user.hsp-unpack")?)
            }
            Self::Always => Ok(true),
        }
    }
}

/// The file system that is mounted where a folder is.
#[derive(Clone, Debug, PartialEq)]
pub struct Mount {
    kind: String,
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
        Self::seen(number.trim(), |process| {
            std::fs::read(format!("/proc/{process}/mountinfo")).ok()
        })
    }

    /// A mount by its number, from the mounts that this process sees and then from the ones of the first.
    /// In a chroot whose root isn't a mount point, only the first process can still see that mount. A
    /// number is of one mount in the whole system, so a first process with other mounts doesn't have it.
    #[cfg(any(target_os = "linux", test))]
    fn seen(number: &str, mounts_of: impl Fn(&str) -> Option<Vec<u8>>) -> Option<Self> {
        ["self", "1"].into_iter().find_map(|process| {
            let mounts = mounts_of(process)?;
            Self::find(&String::from_utf8_lossy(&mounts), number)
        })
    }

    #[cfg(target_vendor = "apple")]
    pub fn of(folder: BorrowedFd<'_>) -> Option<Self> {
        let found = rustix::fs::fstatfs(folder);
        Self::of_mac(found.map(|found| {
            let name = found.f_fstypename.map(core::ffi::c_char::cast_unsigned);
            (found.f_flags, name)
        }))
    }

    /// The one that macOS tells by `f_flags` and `f_fstypename` of `fstatfs`.
    #[cfg(any(target_vendor = "apple", test))]
    fn of_mac(answer: Result<(u32, [u8; 16]), Errno>) -> Option<Self> {
        let (flags, name) = answer.ok()?;
        let name = name.into_iter().take_while(|byte| *byte != 0);
        let options = if flags & IGNORES_OWNERSHIP == 0 {
            ""
        } else {
            "noowners"
        };
        Some(Self {
            kind: name.map(char::from).collect(),
            options: options.to_owned(),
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
                options: mounted.nth(1)?,
            })
        })
    }

    fn told(&self, is_mac: bool) -> Told {
        let kind = self.kind.as_str();
        let hides = || {
            self.options
                .split(',')
                .any(|option| HIDING.contains(&option))
        };
        let always = if is_mac { &SHOWN_ON_MAC[..] } else { &SHOWN };
        if is_mac && self.options == "noowners" {
            Told::Never
        } else if always.contains(&kind) {
            Told::Always
        } else if !is_mac && DISKS.contains(&kind) && !hides() {
            Told::WithAcl
        } else if !is_mac && ["nfs", "nfs4"].contains(&kind) {
            Told::WithAclAndAttributes
        } else {
            Told::Never
        }
    }
}

/// Fails on an old file that can have something which the system doesn't show.
pub fn check_is_told(mount: Option<&Mount>, file: impl AsFd) -> io::Result<()> {
    let file = file.as_fd();
    let told = mount.map_or(Told::Never, |mount| {
        mount.told(cfg!(target_vendor = "apple"))
    });
    let is_told = told.holds(|| lists_acl(file), |name| shows(file, name))?;
    if is_told {
        return Ok(());
    }
    let place = match mount {
        // The type alone is accepted.
        Some(mount)
            if mount.options == "noowners" && SHOWN_ON_MAC.contains(&mount.kind.as_str()) =>
        {
            "as on a mount with noowners".to_owned()
        }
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

/// Whether the file system shows an attribute, also when the file doesn't have it.
fn shows(file: BorrowedFd<'_>, name: &CStr) -> io::Result<bool> {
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

    fn mount(kind: &str, options: &str) -> Mount {
        let [kind, options] = [kind, options].map(str::to_owned);
        Mount { kind, options }
    }

    #[test]
    fn a_mount_is_found_by_its_number() {
        let text = "22 1 0:27 / / rw,relatime shared:1 - btrfs /dev/sda2 rw,subvol=/@\n\
                    222 22 0:59 / /mnt/a\\040-\\040b rw shared:410 master:2 - cifs //server/share rw,vers=3.1.1\n\
                    31 22 0:60 / /mnt/c rw - 9p C:\\134 rw,aname=drvfs;path=C:\\;uid=0\n\
                    32 22 0:61 / /mnt/d rw - fuse.sshfs  rw\n\
                    33 22 0:62 / /mnt/\x0c\r\u{2028}e rw - xfs /dev/sdb1 rw\n\
                    a line of something else\n";
        let cases = [
            ("22", mount("btrfs", "rw,subvol=/@")),
            ("222", mount("cifs", "rw,vers=3.1.1")),
            ("31", mount("9p", "rw,aname=drvfs;path=C:\\;uid=0")),
            ("32", mount("fuse.sshfs", "rw")),
            ("33", mount("xfs", "rw")),
        ];
        for (number, found) in cases {
            assert_eq!(Mount::find(text, number), Some(found));
        }
        for number in ["2", "59", "a", ""] {
            assert_eq!(Mount::find(text, number), None, "{number}");
        }
    }

    #[test]
    fn a_mount_that_this_process_does_not_see_is_asked_of_the_first_one() {
        let ours = "22 1 0:27 / / rw - tmpfs none rw\n";
        let first =
            "22 1 0:27 / / rw - cifs //server/share rw\n31 1 0:60 / /mnt rw - ext4 /dev/sda2 rw\n";
        let seen = |number, ours: Option<&str>, first: Option<&str>| {
            Mount::seen(number, |process| {
                let mounts = match process {
                    "self" => ours,
                    "1" => first,
                    _ => panic!("{process}"),
                };
                mounts.map(|text| text.as_bytes().to_vec())
            })
        };
        let (tmpfs, ext4) = (mount("tmpfs", "rw"), mount("ext4", "rw"));
        assert_eq!(seen("22", Some(ours), Some(first)), Some(tmpfs));
        assert_eq!(seen("31", Some(ours), Some(first)), Some(ext4.clone()));
        assert_eq!(seen("31", None, Some(first)), Some(ext4));
        // Another program can have other mounts, or not be there to ask.
        assert_eq!(seen("32", Some(ours), Some(first)), None);
        assert_eq!(seen("31", Some(ours), None), None);
    }

    #[test]
    fn a_file_is_only_replaced_on_a_mount_that_is_known_to_show_what_it_has() {
        let told = |kind, options| mount(kind, options).told(false);
        for kind in ["tmpfs", "ramfs", "overlay", "vfat", "msdos", "exfat"] {
            assert_eq!(told(kind, "rw"), Told::Always, "{kind}");
        }
        for kind in [
            "ext2", "ext3", "ext4", "btrfs", "xfs", "f2fs", "bcachefs", "zfs",
        ] {
            assert_eq!(told(kind, "rw,relatime"), Told::WithAcl, "{kind}");
            // The options of a mount can hide what the disk has.
            assert_eq!(told(kind, "rw,nouser_xattr,x=y"), Told::Never, "{kind}");
            assert_eq!(told(kind, "rw,noxattr"), Told::Never, "{kind}");
        }
        for kind in ["nfs", "nfs4"] {
            assert_eq!(told(kind, "rw"), Told::WithAclAndAttributes, "{kind}");
        }
        // The last ones are the ones that nobody thought of.
        for kind in [
            "cifs",
            "smb3",
            "smbfs",
            "ntfs",
            "ntfs3",
            "fuseblk",
            "drvfs",
            "vboxsf",
            "9p",
            "virtiofs",
            "fakeowner",
            "fuse",
            "fuse.sshfs",
            "fuse.smbnetfs",
            "fuse.mergerfs",
            "ceph",
            "gpfs",
            "lustre",
            "afs",
            "ecryptfs",
            "ext",
            "apfs",
            "a file system of tomorrow",
            "",
            "overlayx",
            "tmpfs2",
            "ext4x",
            "xfsx",
            "nfs4x",
        ] {
            assert_eq!(told(kind, "rw"), Told::Never, "{kind}");
        }
        for kind in ["apfs", "hfs"] {
            assert_eq!(mount(kind, "").told(true), Told::Always, "{kind}");
        }
        for kind in [
            "smbfs",
            "nfs",
            "macfuse",
            "webdav",
            "ufsd_NTFS",
            "virtiofs",
            "ext4",
            "",
            "apfsx",
            "hfs2",
            "msdos",
            "exfat",
        ] {
            assert_eq!(mount(kind, "").told(true), Told::Never, "{kind}");
        }
    }

    #[test]
    fn a_file_is_not_replaced_on_a_mac_mount_that_ignores_ownership() {
        let ignores = 0x0020_0000; // MNT_IGNORE_OWNERSHIP
        for kind in ["apfs", "hfs"] {
            let mut name = [0; 16];
            name[..kind.len()].copy_from_slice(kind.as_bytes());
            for (flags, options, told) in [
                (0, "", Told::Always),
                (!ignores, "", Told::Always),
                (ignores, "noowners", Told::Never),
                (0x00a0_1000, "noowners", Told::Never),
            ] {
                let found = Mount::of_mac(Ok((flags, name))).unwrap();
                assert_eq!(found, mount(kind, options), "{kind} {flags:#x}");
                assert_eq!(found.told(true), told, "{kind} {flags:#x}");
            }
        }
        assert_eq!(Mount::of_mac(Err(Errno::IO)), None);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_refusal_names_noowners_only_where_the_type_is_accepted_without_it() {
        let file = std::fs::File::open("/proc/self/status").unwrap();
        for (kind, place) in [
            ("apfs", "as on a mount with noowners, so"),
            ("hfs", "as on a mount with noowners, so"),
            ("smbfs", "as on a mount of the type smbfs, so"),
            ("msdos_x", "as on a mount of the type msdos_x, so"),
        ] {
            let found = mount(kind, "noowners");
            let message = check_is_told(Some(&found), &file).unwrap_err().to_string();
            assert!(message.contains(place), "{message}");
        }
    }

    #[test]
    fn nfs_has_to_show_the_acl_and_the_attributes() {
        // The ACL of NFS 4, the one of POSIX and the attributes, as 4.2, 4.0, 3 and ones without ACL show.
        for (nfs4, posix, user, is_told) in [
            (true, false, true, true),
            (false, true, true, true),
            (true, false, false, false),
            (false, true, false, false),
            (false, false, true, false),
            (false, false, false, false),
        ] {
            let shows = |name: &CStr| {
                Ok(if name == c"user.hsp-unpack" {
                    user
                } else {
                    posix
                })
            };
            let found = Told::WithAclAndAttributes
                .holds(|| Ok(nfs4), shows)
                .unwrap();
            assert_eq!(found, is_told, "{nfs4} {posix} {user}");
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

    /// A file of /proc has no ACL and no attribute, as one of a server that shows none.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_file_is_asked_what_its_mount_leaves_open() {
        let file = std::fs::File::open("/proc/self/status").unwrap();
        let check = |kind| check_is_told(Some(&mount(kind, "rw")), &file);
        check("overlay").unwrap();
        check("ext4").unwrap_err();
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
