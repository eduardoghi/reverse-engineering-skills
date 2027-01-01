//! The command line.

use std::path::PathBuf;

use lexopt::prelude::*;

use crate::common::{escape, escape_os};
use crate::mnemonics::VERSIONS;
use crate::text::{Encoding, NameEncoding};

pub const USAGE: &str = "\
Usage:
  hsp-unpack list FILE          size and name of each file of the archive
  hsp-unpack script FILE        imports, COM interfaces, modules and strings of the script
  hsp-unpack disasm FILE        every bytecode token of the script, with its operand and target
  hsp-unpack extract FILE DIR   write the files under DIR, with the scripts decoded
";

pub const ABOUT: &str = "Read programs written in HSP (Hot Soup Processor) without running them.\n";

pub const DETAILS: &str = "\
Options:
  --archive OFFSET           read the DPMX archive at this offset, in decimal or 0x hexadecimal,
                             for a file that has more than one or whose runtime isn't known
  --name-encoding NAME       (list, extract) encoding of the names in the archive, auto, cp932 or
                             cp1252
  --dump OUT                 (script) also write the decoded script to this file
  --encoding NAME            (script, disasm) encoding of the strings, auto, cp932 or utf-8
  --metadata-encoding NAME   (script, disasm) encoding of the names of libraries, functions and
                             classes, auto, cp932 or utf-8
  --hsp-version VERSION      (disasm) names of the opcodes, auto, 3.51, 3.6 or 3.7. With auto, an
                             opcode that 3.6 and 3.7 name differently shows both names
  -h, --help                 show this help
  --version                  show the version

An HSP program is a stock runtime with a DPMX archive appended to it, and what it does is in
start.ax inside that archive. FILE is such a program, the archive alone or, for script and
disasm, a compiled script (.ax). The .ax files of HSP 3.7 are read, but its DPM2 archives aren't.

The runtime opens the archive that its options point to. That is checked for the official
runtimes. One with changed code or data can still open something else, and only a comparison
with the official one tells. --archive skips the check, so what it shows may not be what runs.

extract decodes a file encrypted with #epack only when its own format proves the key of the program.
That is a PNG, GIF, JPEG, BMP, RIFF, Ogg, MIDI or icon file whole from start to end, or a text
that no other key gives. It writes any other as stored, with .encrypted added to its name, and what
the key gives for it beside, with .unconfirmed. That one can be wrong. After 1024 texts, or 65536
keys that read the first 64 bytes of one as text, the others aren't tried. The key is known only
when start.ax is encrypted too, since that tells how the runtime makes it. An .ax that doesn't
decode is written as stored with .scrambled. The known start of a script gives the key of any .ax,
even of one that the program takes as stored or decodes with another key. Such an .ax is also
written as stored with .scrambled, and the script that its start gives goes beside it, with
.unconfirmed. That one may not be what the program reads. In all these cases extract still writes
every file, and then exits with 2. Names can't leave DIR, and a repeated one gets a number.

A file that is already in DIR is replaced only when the new one is complete. Until then, and after
a failure or an interruption, it stays as it was. That takes the right to write in DIR, even for a
file that can be written over, and room for both. The other hard links of a replaced file keep the
old content. Nothing is written through a link, a junction, a pipe, a socket, a device or a folder
under the name of a file, while DIR itself can be a link. Also refused are a read-only file, a
running program, the file being read, a file that changes while its replacement is written, a mount
point, and on Linux and macOS a file in a sticky folder that a group or everyone can write, when it
belongs neither to who extracts nor to the owner of the folder. A refusal or a failure ends
extract with 2 and names the file, and the files written before it stay.

On Linux and macOS, a replaced file keeps its owner, group, permissions and extended attributes,
on Linux with the POSIX ACL, or isn't replaced. An ACL of macOS is lost. The setuid, setgid and
sticky bits are left out. The security.* attributes are the ones that the folder gives, and the
trusted.* ones, which may not be visible without privilege, are then lost. What else the folder
gives a new file stays. In a user namespace, an owner or group that isn't mapped can't be given to
a file, and two of them look the same. DIR is opened once, so swapping it or a folder above it
sends no file elsewhere, and extract ends with 2 when DIR moved. A file is only replaced on a file
system that is known to show all that it has, and new files are written on any. Those are ext2 to ext4,
btrfs, xfs, f2fs, bcachefs and zfs, unless mounted without ACLs or attributes, tmpfs, ramfs, overlay,
FAT and exFAT on Linux, NFS that shows the ACL and the user.* attributes, which takes 4.2, and APFS and
HFS+ on macOS. Every other one refuses, such as a share, an NTFS volume, any mount of FUSE, FAT and
exFAT on macOS, and a folder of the host in a container or virtual machine, and so does a folder whose
mount Linux doesn't tell, as without /proc. A macOS volume that ignores ownership doesn't show the owner
that the disk has, which is then lost.

On Windows, a replaced file keeps its owner, group, DACL, hidden, system and not indexed attributes,
compression, streams and creation time, or isn't replaced. Its new content is written to a temporary
file that has that owner and DACL from the start and that nobody else can open until it is in place,
so nobody who is kept out of the old one can read it. Windows only lets a file belong to who extracts
or to a group that can own files, as an elevated administrator has, so a file of someone else is
refused even when it can be written to, and so is a file of Administrators without elevation. So is a
file in a folder whose entry for OWNER RIGHTS keeps users from changing the DACL of their own files,
as can be set on a share, since Windows doesn't let a new one have that DACL from the start. Where the
DACL of the old file denies its change to the owner too, the empty new file first lets its owner, or
every member of it when it is a group, change the DACL for an instant, and who opens it then can still
do that later. A file that Windows encrypts (EFS) is refused too, and so is one that isn't encrypted
in a folder that is, since the new one would be. The extended attributes of NTFS, the object
identifier, the short name and attributes such as archive, temporary, offline and pinned aren't kept
or can change. None of this is told. DIR and the folders above it can't be renamed while extract runs,
and a folder for which Windows gives no final path, as on some RAM disks and network shares, is
refused.

A file with a SACL is refused, since its entries, such as audit entries, can't be read without a
privilege. That is also one with an integrity label, as in AppData\\LocalLow and each that a process
of low integrity made, and one with the audit entries that the folder gives. Every replacement is
refused in a folder that doesn't tell whether a file has a SACL, as on a Samba server, which an empty
file of extract finds out, while new files are still written there. FAT, exFAT and a UDF volume of this
machine have none. Deleting such a file lets extract write it, but the new one only gets what the
folder gives, which can open a restricted file to others, and the owner, DACL and streams of the old
one are gone.

An owner, a SACL or content of the old file that changes right before the replacement ends extract
with 2, with the new file in place, and so does an old file that Windows doesn't tell about any more
then. FAT, exFAT, some network folders and others don't replace a file that is open, so there the old
file is looked at for the last time right before it is closed, and a change between that and the
replacement is lost and not told.

After SIGKILL or a loss of power, a .hsp-unpack-*.part file can be left where a file was being
replaced, and for a new file too where the system has no file without a name. It can be deleted. On
Windows it is as closed as the old file was when the writing began, so it can be open to someone who
lost access after that. Another program that writes in DIR can still get in the way, so the safe
place is a new folder that only you can write. Nothing is flushed to the disk, so a power failure
can also lose what was just written.

The archive doesn't say the encoding of its names, so with auto all of them are read in the one
that they fit. If they fit both, a warning says so, and CP1252 is used only when each character
outside ASCII in it is an accented letter or the oe ligature, with no more than two in a row.

Limits:
  1 GiB of output, and of an input that isn't a regular file
  64 MiB for a script, and extract writes a larger one as stored
  256 MiB of strings that overlap in a script
  1048576 files in an archive

Exit codes are 0 when everything was read, 2 when the command line or the file is refused, when
the output can't be written or when it lacks something, 130 when extract is interrupted and 141
when the reader of the output stops. What the output lacks is said in stderr after all that could
be read. It can be a file written as stored, an archive left out because no start.ax tells which one
runs, an instruction with a problem, an unknown opcode, an invalid reference or a string that the
bytecode refers to outside DS.

A warning in stderr doesn't change the code, unless stderr refuses it, which gives 2. It tells that
the encoding of a text or a name isn't sure, that extract gave a file another name, that the program
may not run the archive chosen with --archive, that an official runtime wouldn't start the start.ax
of an archive without one, that no file of the archive has some of its bytes, or that opcodes belong
to a plug-in, whose DLL alone tells what they do.
";

pub enum Request {
    Help,
    Version,
    Read(Command),
}

pub struct Command {
    pub file: PathBuf,
    pub archive: Option<u64>,
    pub action: Action,
}

/// The encoding of the names is chosen by them when it is `None`.
pub enum Action {
    List {
        names: Option<NameEncoding>,
    },
    Extract {
        folder: PathBuf,
        names: Option<NameEncoding>,
    },
    Script {
        dump: Option<PathBuf>,
        encodings: Encodings,
    },
    Disasm {
        /// Index of `VERSIONS`.
        version: Option<usize>,
        encodings: Encodings,
    },
}

/// Each one is chosen by the text when it is `None`.
#[derive(Clone, Copy, Default)]
pub struct Encodings {
    pub strings: Option<Encoding>,
    pub metadata: Option<Encoding>,
}

/// Reads the arguments from left to right. The first one that is wrong or asks for the help
/// decides.
pub fn parse(mut args: lexopt::Parser) -> Result<Request, String> {
    let mut command = None;
    let (mut archive, mut names, mut dump, mut version) = (None, None, None, None);
    let mut encodings = Encodings::default();
    let mut paths = Vec::new();
    while let Some(arg) = args.next().map_err(|error| escape(&error.to_string()))? {
        let option = match (arg, command) {
            (Short('h') | Long("help"), _) => return Ok(Request::Help),
            (Long("version"), _) => return Ok(Request::Version),
            (Value(name), None) => {
                let mut known = ["list", "script", "disasm", "extract"].into_iter();
                command = known.find(|known| name == *known);
                if command.is_none() {
                    return Err(format!("unknown command {}", escape_os(&name)));
                }
                continue;
            }
            (Value(path), Some(name)) => {
                if paths.len() == if name == "extract" { 2 } else { 1 } {
                    return Err(format!("unexpected argument {}", escape_os(&path)));
                }
                // An unset variable of a shell script would make DIR the current folder.
                if path.is_empty() {
                    return Err("an argument is empty".to_owned());
                }
                paths.push(PathBuf::from(path));
                continue;
            }
            (Long("archive"), Some(_)) => "archive",
            (Long("name-encoding"), Some("list" | "extract")) => "name-encoding",
            (Long("dump"), Some("script")) => "dump",
            (Long("hsp-version"), Some("disasm")) => "hsp-version",
            (Long("encoding"), Some("script" | "disasm")) => "encoding",
            (Long("metadata-encoding"), Some("script" | "disasm")) => "metadata-encoding",
            (Long(name), _) => return Err(format!("unknown option --{}", escape(name))),
            (Short(name), _) => {
                return Err(format!("unknown option -{}", escape(&name.to_string())));
            }
        };
        let value = args.value().map_err(|error| escape(&error.to_string()))?;
        let text = value.to_string_lossy();
        let wrong = |expected: &str| {
            let value = escape_os(&value);
            Err(format!("--{option} takes {expected}, not {value}"))
        };
        match option {
            "dump" => dump = Some(PathBuf::from(&value)),
            "archive" => match offset(&text) {
                Some(offset) => archive = Some(offset),
                None => return wrong("an offset in decimal or 0x hexadecimal"),
            },
            "name-encoding" => {
                names = match &*text {
                    "auto" => None,
                    "cp932" => Some(NameEncoding::Cp932),
                    "cp1252" => Some(NameEncoding::Cp1252),
                    _ => return wrong("auto, cp932 or cp1252"),
                }
            }
            "hsp-version" => {
                version = VERSIONS.iter().position(|version| *version == text);
                if version.is_none() && text != "auto" {
                    return wrong("auto, 3.51, 3.6 or 3.7");
                }
            }
            _ => {
                let encoding = match &*text {
                    "auto" => None,
                    "cp932" => Some(Encoding::Cp932),
                    "utf-8" => Some(Encoding::Utf8),
                    _ => return wrong("auto, cp932 or utf-8"),
                };
                if option == "encoding" {
                    encodings.strings = encoding;
                } else {
                    encodings.metadata = encoding;
                }
            }
        }
    }
    let command = command.ok_or("no command given")?;
    let mut paths = paths.into_iter();
    let file = paths.next().ok_or(format!("{command} needs a file"))?;
    let action = match command {
        "list" => Action::List { names },
        "script" => Action::Script { dump, encodings },
        "disasm" => Action::Disasm { version, encodings },
        _ => Action::Extract {
            folder: paths.next().ok_or("extract needs a file and a folder")?,
            names,
        },
    };
    Ok(Request::Read(Command {
        file,
        archive,
        action,
    }))
}

fn offset(text: &str) -> Option<u64> {
    let digits = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X"));
    let (digits, radix) = digits.map_or((text, 10), |digits| (digits, 16));
    // from_str_radix would take a sign.
    if digits.starts_with('+') {
        return None;
    }
    u64::from_str_radix(digits, radix).ok()
}

#[cfg(test)]
mod tests {
    use std::ffi::OsString;

    use super::*;

    fn run(args: &[&str]) -> Result<Request, String> {
        parse(lexopt::Parser::from_args(args.iter().map(OsString::from)))
    }

    #[test]
    fn the_first_problem_or_request_decides() {
        assert!(matches!(run(&["list", "-h", "--nope"]), Ok(Request::Help)));
        assert!(matches!(run(&["--version", "-h"]), Ok(Request::Version)));
        for (args, message) in [
            (&["--nope", "--help"][..], "unknown option --nope"),
            (&["run"], "unknown command run"),
            (&[], "no command given"),
            (&["list"], "list needs a file"),
            (&["extract", "a"], "extract needs a file and a folder"),
            (&["extract", "a", ""], "an argument is empty"),
            (&["list", "a", "b\n"], "unexpected argument b\\n"),
            (&["list", "a", "--dump", "b"], "unknown option --dump"),
            (&["list", "a", "--arch=1"], "unknown option --arch"),
            (&["disasm", "a", "-x"], "unknown option -x"),
            (
                &["list", "a", "--name-encoding", "utf-8"],
                "--name-encoding takes auto, cp932 or cp1252, not utf-8",
            ),
        ] {
            assert_eq!(run(args).err().as_deref(), Some(message));
        }
    }

    #[test]
    fn an_offset_is_decimal_or_hexadecimal() {
        assert_eq!(offset("155648"), Some(0x26000));
        assert_eq!(offset("0x2A"), Some(42));
        for wrong in ["", "0x", "-1", "+1", "0x+1", "1_0", "0o7", "a"] {
            assert_eq!(offset(wrong), None, "{wrong}");
        }
    }
}
