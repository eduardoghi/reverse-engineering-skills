//! The command line.

use std::ffi::OsString;

use crate::common::escape_os;

pub const USAGE: &str = "usage: ue-locres [-h] [--version] file [text ...]";

pub const HELP: &str = "\
usage: ue-locres [-h] [--version] file [text ...]

Print the strings of an Unreal Engine localization file (.locres).

  file        the .locres file
  text        keep the entries whose key or text contains one of these, in any
              case
  -h, --help  show this help and exit
  --version   show the version and exit
  --          what follows is a file or a text, even with a hyphen in front

Prints namespace, key and text separated by tabs, one entry per line. Tabs,
line breaks, backslashes and unprintable characters are escaped.

Reads the legacy format, which has no magic number, and the versions 1 to 3.
An entry whose text isn't in the file, because its index is past the table of
texts, prints with no text, and the exit code is 1 after everything is printed.
It is also 1 when a text has fewer entries than its reference count, since some
are then missing or point at another text, and when the bytes between the
entries and the table look like entries that a damaged count left out. That is
when they aren't all zero and no entry uses some text or the file says that it
has more entries. In version 1, which has neither count, bytes enough for one
entry do.

What else doesn't add up in a file that can be read is reported on stderr and
doesn't change the exit code, unless stderr refuses the message, which gives 1.
That is a number of entries that doesn't match the entries, which Unreal only
uses to reserve memory, texts of the table that no entry uses, texts with more
entries than their reference count, which some tools write as 1, strings that
are neither ASCII nor valid UTF-16, which print as Latin-1 or with escapes such
as \\xd800, and bytes that nothing describes, before the table or at the end.
Bytes at the end of a file with no magic number make it unreadable.

Exit codes:
  0    every entry was printed with its text, or every one that has a text
       asked for
  1    the file can't be read, isn't a .locres or passes a limit, entries or
       their texts are missing from what it has, or the output can't be written
  2    the command line is wrong
  141  the reader of the output stopped early

Limits: a file of 256 MiB, and 1 GiB of output, which ends at a whole line.
";

#[derive(Debug, PartialEq)]
pub enum Command {
    Help,
    Version,
    Print { file: OsString, texts: Vec<String> },
}

/// Reads the arguments from left to right. The first one that is wrong or asks for the help decides.
pub fn parse(args: impl IntoIterator<Item = OsString>) -> Result<Command, String> {
    let mut args = args.into_iter();
    let mut file = None;
    let mut texts: Vec<OsString> = Vec::new();
    while let Some(arg) = args.next() {
        match arg.as_encoded_bytes() {
            b"-h" | b"--help" => return Ok(Command::Help),
            b"--version" => return Ok(Command::Version),
            b"--" => {
                file = file.or_else(|| args.next());
                texts.extend(args);
                break;
            }
            [b'-', _, ..] => return Err(format!("unrecognized argument: {}", escape_os(&arg))),
            _ if file.is_none() => file = Some(arg),
            _ => texts.push(arg),
        }
    }
    let file = file.ok_or("the following arguments are required: file")?;
    // It would match nothing, as if the file didn't have it.
    let unicode = |text: OsString| {
        text.into_string().map_err(|text| {
            format!(
                "a text to look for isn't valid Unicode: {}",
                escape_os(&text)
            )
        })
    };
    let texts = texts.into_iter().map(unicode).collect::<Result<_, _>>()?;
    Ok(Command::Print { file, texts })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(args: &[&str]) -> Result<Command, String> {
        parse(args.iter().map(OsString::from))
    }

    fn print(file: &str, texts: &[&str]) -> Result<Command, String> {
        Ok(Command::Print {
            file: file.into(),
            texts: texts.iter().copied().map(String::from).collect(),
        })
    }

    #[test]
    fn only_a_double_hyphen_lets_a_text_start_with_one() {
        assert_eq!(run(&["-"]), print("-", &[]));
        assert_eq!(run(&["f", "a", "-"]), print("f", &["a", "-"]));
        assert_eq!(run(&["f", "--", "-x", "--"]), print("f", &["-x", "--"]));
        assert_eq!(run(&["--", "-f", "-x"]), print("-f", &["-x"]));
        for arg in ["-x", "-5", "- a", "--he", "-hx", "--help=1", "---"] {
            let error = Err(format!("unrecognized argument: {arg}"));
            assert_eq!(run(&["f", arg]), error);
        }
    }

    #[test]
    fn the_first_problem_or_request_decides() {
        assert_eq!(run(&["f", "--help", "-x"]), Ok(Command::Help));
        assert_eq!(run(&["--version", "-h"]), Ok(Command::Version));
        assert!(run(&["-x", "--help"]).is_err());
        let missing = Err("the following arguments are required: file".into());
        assert_eq!(run(&[]), missing);
        assert_eq!(run(&["--"]), missing);
    }
}
