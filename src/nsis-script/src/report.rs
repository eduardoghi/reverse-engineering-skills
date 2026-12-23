//! Prints the script of an installer.

use std::cmp::Reverse;
use std::collections::HashMap;
use std::io::{self, Write};

use crate::actions::{Action, action, count_name};
use crate::script::{MAX_WORK, OutOfWork, Script};

/// The characters this tool prints, and the room it keeps for the lines that say where it stopped, each well under 300
/// characters.
const MAX_OUTPUT: usize = 32 << 20;
const STOP_ROOM: usize = 1024;
/// NSIS_MAX_STRLEN of the standard distribution and of the large-strings one. GetNSISString of the installer stops
/// writing a text there, nested language strings included, so the installer uses no more of what the file stores.
const RUNTIME_STRLEN: usize = 1024;
const LARGE_RUNTIME_STRLEN: usize = 8192;
/// The instruction that pushes a text or pops one.
const PUSH_POP: i64 = 31;

/// Output that stops at a number of characters.
struct Output<W> {
    out: W,
    left: usize,
}

impl<W: Write> Output<W> {
    /// Takes the room of a line that the caller then writes, or returns false when it doesn't fit.
    fn take(&mut self, characters: usize) -> bool {
        let left = self.left.checked_sub(characters.saturating_add(1));
        self.left = left.unwrap_or(self.left);
        left.is_some()
    }

    /// Prints a line of ASCII while it fits, or returns false.
    fn line(&mut self, line: &str) -> io::Result<bool> {
        let fits = self.take(line.len());
        if fits {
            writeln!(self.out, "{line}")?;
        }
        Ok(fits)
    }
}

/// Why the actions stop before the last one.
enum Stop {
    Work,
    Room,
}

/// Prints an action whole, or nothing of it.
fn print_action(
    script: &mut Script,
    action: Action,
    out: &mut Output<impl Write>,
) -> io::Result<Result<(), Stop>> {
    let mut parameters = Vec::with_capacity(action.fields.len());
    for field in action.fields {
        match script.resolve(field) {
            Ok(parameter) => parameters.push(parameter),
            Err(OutOfWork) => return Ok(Err(Stop::Work)),
        }
    }
    let used = parameters
        .iter()
        .rposition(|parameter| !parameter.text.is_empty());
    let printed = used.map_or(0, |last| last + 1).max(action.keep);
    let shown = parameters
        .iter()
        .take(printed)
        .map(|parameter| match parameter.text.shown() {
            "" => "\"\"",
            text => text,
        });
    let mut notes = String::new();
    for (parameter, number) in parameters.iter().zip(1..) {
        if parameter.known > RUNTIME_STRLEN {
            notes += &format!(
                "\n  (parameter {number} has at least {} characters, and the installer uses no more than its first \
                 {RUNTIME_STRLEN}, or {LARGE_RUNTIME_STRLEN} with the large-strings build of NSIS)",
                parameter.known
            );
        }
    }
    let characters: usize = shown.clone().map(|text| 1 + text.chars().count()).sum();
    if !out.take(action.name.len() + characters + notes.len()) {
        return Ok(Err(Stop::Room));
    }
    write!(out.out, "{}", action.name)?;
    for text in shown {
        write!(out.out, "\t{text}")?;
    }
    writeln!(out.out, "{notes}")?;
    Ok(Ok(()))
}

/// Prints the script and returns whether the output is complete.
pub fn print(script: &mut Script, strings: bool, out: impl Write) -> io::Result<bool> {
    let left = MAX_OUTPUT - STOP_ROOM;
    let mut out = Output { out, left };
    let out_of_work = format!("text processing reached its limit of {MAX_WORK} work units");
    // How many times each instruction appears, with its place among the first times.
    let mut counts: HashMap<String, (usize, u64)> = HashMap::new();
    let mut complete = true;
    let mut pushed = Vec::new();
    let copies = usize::from(script.build.uninstalls);
    for index in 0..copies + script.len() {
        let entry = match index.checked_sub(copies) {
            Some(index) => script.entry(index),
            None => script.self_copy(),
        };
        script.check(&entry);
        let action = action(&entry, &pushed);
        let name = action
            .as_ref()
            .and_then(|action| action.name.split(' ').next());
        let name = name.map_or_else(|| count_name(entry.opcode), str::to_owned);
        let place = counts.len();
        counts.entry(name).or_insert((place, 0)).1 += 1;
        // Once the output is incomplete, the instructions are still counted.
        if complete
            && let Some(action) = action
            && let Err(stop) = print_action(script, action, &mut out)?
        {
            complete = false;
            let reason = match stop {
                Stop::Work => &out_of_work,
                Stop::Room => {
                    &format!("the actions reached the {MAX_OUTPUT} characters this tool prints")
                }
            };
            writeln!(
                out.out,
                "[output stopped before instruction {} of {}, since {reason}, so the actions from there on aren't shown]",
                index.saturating_sub(copies),
                script.len()
            )?;
        }
        match entry.parameters {
            [text, 0, 0, ..] if entry.opcode == PUSH_POP => pushed.push(text),
            _ => pushed.clear(),
        }
    }
    out.line("")?;
    if out.line("[Instructions]")? {
        let mut counts: Vec<_> = counts.into_iter().collect();
        counts.sort_unstable_by_key(|&(_, (place, count))| (Reverse(count), place));
        for (name, (_, count)) in counts {
            if !out.line(&format!("{count}\t{name}"))? {
                writeln!(
                    out.out,
                    "[the counts stop here, past the characters this tool prints]"
                )?;
                complete = false;
                break;
            }
        }
    } else {
        writeln!(
            out.out,
            "[Instructions] isn't printed, since it would pass the characters this tool prints"
        )?;
        complete = false;
    }
    if script.indirect > 0 {
        let jumps = match script.indirect {
            1 => "1 instruction jumps",
            more => &format!("{more} instructions jump"),
        };
        writeln!(
            out.out,
            "[{jumps} to an address kept in a variable, which this doesn't follow, so more may run than what is listed]"
        )?;
    }
    if !strings {
        return Ok(complete);
    }
    if !complete {
        writeln!(
            out.out,
            "[Strings] isn't printed, since the output is already incomplete"
        )?;
        return Ok(false);
    }
    out.line("")?;
    out.line("[Strings]")?;
    // The first character of the table is the empty text.
    let mut from = 1;
    loop {
        match script.next_string(&mut from) {
            Ok(None) => return Ok(true),
            Ok(Some((offset, text))) => {
                let characters = text.shown().chars().count();
                if !out.take(offset.to_string().len() + 1 + characters) {
                    writeln!(
                        out.out,
                        "[the strings stop at {offset}, past the characters this tool prints]"
                    )?;
                    return Ok(false);
                }
                writeln!(out.out, "{offset}\t{}", text.shown())?;
            }
            Err(OutOfWork) => {
                writeln!(out.out, "[the strings stop here, since {out_of_work}]")?;
                return Ok(false);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_line_that_does_not_fit_is_left_out_whole() {
        let mut out = Output {
            out: Vec::new(),
            left: 6,
        };
        assert!(out.line("abc").unwrap());
        assert_eq!(out.left, 2);
        assert!(!out.line("ab").unwrap());
        assert!(out.line("a").unwrap());
        assert!(!out.take(usize::MAX));
        assert_eq!(out.out, b"abc\na\n");
    }
}
