//! The command line.

use std::ffi::OsString;

use crate::common::escape_os;

pub const USAGE: &str = "usage: nsis-script [-h] [--version] [--strings] file";

pub const HELP: &str = "\
usage: nsis-script [-h] [--version] [--strings] file

Print what an NSIS installer does without running it.

  file        the installer
  --strings   also print the string table
  -h, --help  show this help and exit
  --version   show the version and exit
  --          what follows is a file, even with a hyphen in front

7-Zip extracts the files of an NSIS installer but doesn't show its script,
which is the part that says what runs. This unpacks the header and prints each
instruction that touches the system, such as the files it extracts, the
programs it runs and the registry keys it writes. Jumps, comparisons and page
logic are counted, not printed, so this says what an installer can do and not
when. A jump or a call to an address kept in a variable isn't followed, and a
line after the counts says how many there are. An uninstaller starts by copying
itself and running a command, which print first as CopyAndRunItself.

Reads NSIS 3 Unicode installers compressed with LZMA or deflate, or not
compressed. ANSI and 64-bit installers, bzip2 and the Unicode fork of NSIS 2 are
refused. So is an installer whose code or texts aren't all before its data and in
the first 16 MiB of the file, which is all that is looked at, or whose program has
the texts of NSIS and isn't laid out as the NSIS compiler writes it, or has what
tells how the installer reads itself outside its code, headers and resources. The
logging distribution, built with NSIS_CONFIG_LOG, numbers some opcodes
differently, and a text in the code of its installers tells them from the others.
An opcode without a name prints with its number in the standard distribution.

An installer has the code of one method of compression, and its data could read
as something else with another. This reads the header with the method that the
code of the installer has, which it tells from a few texts and numbers of each
build. It doesn't compare that code with an official one, so an installer whose
code was changed, also by putting in or taking out one of those, can still run
something else.

Each instruction prints its parameters in the order of the script, separated by
tabs, with \"\" for an empty one followed by others. A plug-in takes its
parameters from the stack, so CallInstDLL prints after the function what the
instructions right before it push. A language string prints its text, or the
text of each language when they differ. Unprintable characters are escaped.

Exit codes:
  0    the output is complete
  2    the file can't be read or is refused, the output stops at a limit, the
       installer reaches code or texts that its header doesn't declare, its
       code is packed or isn't a usual one, so how it reads its header can't be
       checked, the output can't be written, or the command line is wrong.
       Stderr says which
  141  the reader of the output stopped early

The checksum of the installer isn't verified. One that is wrong prints as usual,
although the installer would refuse to run.

Limits: a file of 4 GiB, with the code of the installer before its data and in
its first 16 MiB, a header of 64 MiB with 65,536 languages, compressed data of
64 KiB plus twice the header, a deflate block for each 64 bytes of the header
plus 16,384, 8 Mi characters of text to resolve, 8191 characters that language
strings add to a text, and 32 Mi characters of output. The memory it takes
depends on the header and not on the size of the file.
";

#[derive(Debug, PartialEq)]
pub enum Command {
    Help,
    Version,
    Print { file: OsString, strings: bool },
}

/// Reads the arguments from left to right. The first one that is wrong or asks for the help decides.
pub fn parse(args: impl IntoIterator<Item = OsString>) -> Result<Command, String> {
    let (mut file, mut strings, mut options) = (None, false, true);
    for arg in args {
        match arg.as_encoded_bytes() {
            b"--" if options => options = false,
            b"-h" | b"--help" if options => return Ok(Command::Help),
            b"--version" if options => return Ok(Command::Version),
            b"--strings" if options => strings = true,
            [b'-', _, ..] if options => {
                return Err(format!("unrecognized argument: {}", escape_os(&arg)));
            }
            _ if file.is_none() => file = Some(arg),
            _ => {
                return Err(format!(
                    "only one file is taken, and this is another: {}",
                    escape_os(&arg)
                ));
            }
        }
    }
    let file = file.ok_or("the following arguments are required: file")?;
    Ok(Command::Print { file, strings })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(args: &[&str]) -> Result<Command, String> {
        parse(args.iter().map(OsString::from))
    }

    fn print(file: &str, strings: bool) -> Result<Command, String> {
        let file = file.into();
        Ok(Command::Print { file, strings })
    }

    #[test]
    fn only_a_double_hyphen_lets_a_file_start_with_one() {
        assert_eq!(run(&["-"]), print("-", false));
        assert_eq!(run(&["f", "--strings"]), print("f", true));
        assert_eq!(
            run(&["--strings", "--", "--strings"]),
            print("--strings", true)
        );
        assert_eq!(run(&["--", "--"]), print("--", false));
        for arg in [
            "-x",
            "--str",
            "--strings=1",
            "--strings\u{e9}",
            "-hx",
            "---",
        ] {
            assert_eq!(
                run(&["f", arg]),
                Err(format!("unrecognized argument: {arg}"))
            );
        }
    }

    #[test]
    fn the_first_problem_or_request_decides() {
        assert_eq!(run(&["f", "--help", "-x"]), Ok(Command::Help));
        assert_eq!(run(&["--version", "-h"]), Ok(Command::Version));
        assert!(run(&["-x", "--help"]).is_err());
        assert!(run(&["f", "g", "--help"]).is_err());
        assert!(run(&["f", "--", "--help"]).is_err());
        assert!(run(&["--strings"]).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn an_option_that_is_not_utf8_is_no_file() {
        use std::os::unix::ffi::OsStringExt;
        let args = |arg: &[u8]| parse([OsString::from_vec(arg.to_vec())]);
        assert_eq!(
            args(b"-\xff\n"),
            Err("unrecognized argument: -\\udcff\\n".into())
        );
        assert!(args(b"\xff").is_ok());
    }
}
