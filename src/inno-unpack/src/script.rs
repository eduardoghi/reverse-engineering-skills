//! The compiled PascalScript of the [Code] section, read as TPSExec.LoadData does in uPSRuntime.pas.

use std::cell::Cell;
use std::ops::Range;

use crate::TOOL;
use crate::common::{self, complain, escape, quote};
use crate::cursor::Cursor;
use crate::engine;
use crate::error::{Error, Result, fail};
use crate::output::{Output, fold, hex, visible};
use crate::report::named;
use crate::setup::Setup;

pub const SCRIPT_ID: &[u8] = b"IFPS";
/// Every type and procedure becomes a record of some tens of bytes, so the script has a limit of its own.
const MAX_SCRIPT: usize = 1 << 24;
/// The builds that TPSExec.LoadData takes.
const BUILDS: Range<u32> = 12..24;
const NO_MAIN: u32 = u32::MAX;
const PROC_EXTERNAL: u8 = 1;
const PROC_EXPORTED: u8 = 2;
const PROC_ATTRIBUTES: u8 = 4;
const EXPORTED_TYPE: u8 = 0x80;
#[rustfmt::skip]
const TYPE_NAMES: [&str; 30] = [
    "return", "u8", "s8", "u16", "s16", "u32", "s32", "single", "double", "extended", "string",
    "record", "array", "pointer", "pchar", "resource", "variant", "s64", "char", "widestring",
    "widechar", "procptr", "staticarray", "set", "currency", "class", "interface", "notification",
    "unicodestring", "u64",
];
const CALC: [&str; 10] = ["+", "-", "*", "/", "mod", "shl", "shr", "and", "or", "xor"];
const COMPARE: [&str; 8] = [">=", "<=", ">", "<", "<>", "=", "in", "is"];

struct Type<'a> {
    base: u8,
    name: &'a [u8],
    /// Number of elements of a set, which gives the size of its constants.
    bits: u32,
}

enum Body<'a> {
    External { declaration: &'a [u8] },
    Code { offset: u32, size: u32 },
}

struct Proc<'a> {
    name: &'a [u8],
    body: Body<'a>,
    /// What the event attributes name, already escaped. Setup calls the procedure for each of them (GetProcNos in
    /// Setup.ScriptRunner.pas).
    events: Vec<String>,
}

pub struct Script<'a> {
    code: &'a [u8],
    is_64bit: Option<bool>,
    build: u32,
    main: u32,
    types: Vec<Type<'a>>,
    procs: Vec<Proc<'a>>,
    variables: Vec<(u32, &'a [u8])>,
    /// Where the bodies of the procedures start.
    code_start: usize,
    interfaces: Vec<Range<usize>>,
    /// Operators and types that aren't in the tables above.
    unknown: Cell<usize>,
}

pub fn check_size(code: &[u8]) -> Result<()> {
    if code.len() > MAX_SCRIPT {
        return fail(format!(
            "a compiled script of {} bytes is larger than any this tool reads",
            code.len()
        ));
    }
    Ok(())
}

pub fn latin1(raw: &[u8]) -> String {
    raw.iter().copied().map(char::from).collect()
}

/// Text of a name the compiler writes in UTF-8, or byte by byte when it isn't UTF-8.
fn declared_text(raw: Vec<u8>) -> String {
    String::from_utf8(raw).unwrap_or_else(|error| latin1(error.as_bytes()))
}

/// What a declaration of uPSCompiler.pas names, or None for another kind. `dll:` holds the library and the function up
/// to zero bytes, `class:` the class and the method or property up to the second |, then binary flags, and `intf:` a
/// dot and the number of the method, 4 bytes.
pub fn declared_name(declaration: &[u8]) -> Option<String> {
    if let Some(rest) = declaration.strip_prefix(b"dll:") {
        let parts: Vec<_> = rest
            .split(|&byte| byte == 0)
            .take(2)
            .filter(|part| !part.is_empty())
            .collect();
        return Some(declared_text(
            [b"dll:", parts.join(&b' ').as_slice()].concat(),
        ));
    }
    if let Some(rest) = declaration.strip_prefix(b"class:") {
        let mut ends = (1..).zip(rest).filter(|(_, byte)| **byte == b'|');
        let end = ends.nth(1).map_or(rest.len(), |(end, _)| end);
        return Some(declared_text(
            [b"class:", rest.get(..end).unwrap_or_default()].concat(),
        ));
    }
    let rest = declaration.strip_prefix(b"intf:")?;
    Some(
        match rest.strip_prefix(b".").and_then(|rest| rest.first_chunk()) {
            Some(number) => format!("intf:method {}", u32::from_le_bytes(*number)),
            None => "intf:?".to_owned(),
        },
    )
}

fn quoted(text: &str) -> String {
    format!("\"{}\"", escape(text))
}

/// A character between quotes, as Python shows it, which doubles the backslash of an escape.
fn quoted_char(char: &str) -> String {
    let mut text = String::new();
    quote(&mut text, &escape(char));
    text
}

fn float(value: f64) -> String {
    let mut text = String::new();
    common::float(&mut text, value);
    text
}

/// A Currency, which counts ten-thousandths.
fn currency(value: i64) -> String {
    let (sign, size) = (if value < 0 { "-" } else { "" }, value.unsigned_abs());
    format!("{sign}{}.{:04}", size / 10_000, size % 10_000)
}

impl<'a> Script<'a> {
    pub fn parse(code: &'a [u8], is_64bit: Option<bool>) -> Result<Self> {
        check_size(code)?;
        let mut cursor = Cursor::new(code, 0);
        if cursor.take(4)? != SCRIPT_ID {
            return fail("not a compiled script");
        }
        let build = cursor.u32()?;
        let counts = [cursor.u32()?, cursor.u32()?, cursor.u32()?];
        let main = cursor.u32()?;
        cursor.u32()?; // size of the import table
        if counts.iter().any(|&count| count as usize > code.len()) {
            return fail("entry counts make no sense for a compiled script");
        }
        let mut script = Script {
            code,
            is_64bit,
            build,
            main,
            types: Vec::new(),
            procs: Vec::new(),
            variables: Vec::new(),
            code_start: 0,
            interfaces: Vec::new(),
            unknown: Cell::new(0),
        };
        for _ in 0..counts[0] {
            let next = script.read_type(&mut cursor)?;
            script.types.push(next);
        }
        for _ in 0..counts[1] {
            let next = script.read_proc(&mut cursor)?;
            script.procs.push(next);
        }
        for _ in 0..counts[2] {
            let kind = cursor.u32()?;
            let name = if cursor.u8()? & 1 != 0 {
                cursor.blob()?
            } else {
                b""
            };
            script.variables.push((kind, name));
        }
        script.code_start = cursor.pos;
        Ok(script)
    }

    /// Interface declarations found in the procedure table, or nothing when the table isn't one that TPSExec.LoadData
    /// would load. Their binary parts look like text to a scan.
    pub fn trusted_interfaces(&self) -> &[Range<usize>] {
        let valid_main = self.main == NO_MAIN || (self.main as usize) < self.procs.len();
        let valid_body = |proc: &Proc| match proc.body {
            Body::External { .. } => true,
            Body::Code { offset, size } => self
                .body_range(offset, size)
                .is_some_and(|body| !body.is_empty()),
        };
        let valid = BUILDS.contains(&self.build) && valid_main && self.procs.iter().all(valid_body);
        if valid { &self.interfaces } else { &[] }
    }

    fn body_range(&self, offset: u32, size: u32) -> Option<Range<usize>> {
        let (start, size) = (offset as usize, size as usize);
        let end = start.checked_add(size)?;
        (start >= self.code_start && end <= self.code.len()).then_some(start..end)
    }

    /// Reads the attributes that follow a type or a procedure and returns the events they name.
    fn attributes(&self, cursor: &mut Cursor<'a>) -> Result<Vec<String>> {
        let mut events = Vec::new();
        if self.build < 21 {
            return Ok(events);
        }
        for _ in 0..cursor.u32()? {
            let name = cursor.blob()?;
            let count = cursor.u32()?;
            let mut first = None;
            for _ in 0..count {
                let kind = cursor.u32()?;
                let value = self.immediate(cursor, kind)?;
                first.get_or_insert(value);
            }
            let event = first.filter(|_| count == 1 && name.eq_ignore_ascii_case(b"event"));
            events
                .extend(event.and_then(|value| {
                    Some(value.strip_prefix('"')?.strip_suffix('"')?.to_owned())
                }));
        }
        Ok(events)
    }

    fn read_type(&self, cursor: &mut Cursor<'a>) -> Result<Type<'a>> {
        let raw = cursor.u8()?;
        let base = raw & !EXPORTED_TYPE;
        let mut bits = 0;
        match base {
            21 | 25 => {
                cursor.blob()?;
            }
            26 => {
                cursor.take(16)?;
            }
            23 => bits = cursor.u32()?,
            22 => {
                cursor.take(if self.build >= 21 { 12 } else { 8 })?;
            }
            12 => {
                cursor.u32()?;
            }
            11 => {
                let fields = cursor.u32()? as usize;
                cursor.take(fields.saturating_mul(4))?;
            }
            _ => {}
        }
        let name = if raw & EXPORTED_TYPE != 0 {
            cursor.blob()?
        } else {
            b""
        };
        self.attributes(cursor)?;
        if usize::from(base) >= TYPE_NAMES.len() {
            self.unknown.update(|count| count + 1);
        }
        Ok(Type { base, name, bits })
    }

    fn read_proc(&mut self, cursor: &mut Cursor<'a>) -> Result<Proc<'a>> {
        let flags = cursor.u8()?;
        let mut name: &[u8] = b"";
        let body = if flags & PROC_EXTERNAL != 0 {
            let size = cursor.u8()?;
            name = cursor.take(size.into())?;
            let mut declaration: &[u8] = b"";
            if flags & PROC_EXPORTED != 0 {
                declaration = cursor.blob()?;
                if declaration.len() >= 10 && declaration.starts_with(b"intf:.") {
                    self.interfaces
                        .push(cursor.pos - declaration.len()..cursor.pos);
                }
            }
            Body::External { declaration }
        } else {
            let (offset, size) = (cursor.u32()?, cursor.u32()?);
            if flags & PROC_EXPORTED != 0 {
                name = cursor.blob()?;
                cursor.blob()?;
            }
            Body::Code { offset, size }
        };
        let events = if flags & PROC_ATTRIBUTES != 0 {
            self.attributes(cursor)?
        } else {
            Vec::new()
        };
        Ok(Proc { name, body, events })
    }

    fn proc_name(&self, index: u32) -> Result<String> {
        let Some(proc) = self.procs.get(index as usize) else {
            return fail(format!("call to procedure {index}, which doesn't exist"));
        };
        if !proc.name.is_empty() {
            return Ok(escape(&latin1(proc.name)));
        }
        let declared = match proc.body {
            Body::External { declaration } => declared_name(declaration),
            Body::Code { .. } => None,
        };
        Ok(declared.map_or_else(|| format!("proc_{index}"), |name| escape(&name)))
    }

    fn type_name(&self, index: u32) -> String {
        match self.types.get(index as usize) {
            None => {
                self.unknown.update(|count| count + 1);
                format!("type_{index}")
            }
            Some(kind) if !kind.name.is_empty() => escape(&latin1(kind.name)),
            Some(kind) => named(&TYPE_NAMES, kind.base, ""),
        }
    }

    fn operator(&self, names: &[&str], number: u8) -> String {
        if usize::from(number) >= names.len() {
            self.unknown.update(|count| count + 1);
        }
        named(names, number, "op_")
    }

    fn immediate(&self, cursor: &mut Cursor<'a>, type_index: u32) -> Result<String> {
        let Some(kind) = self.types.get(type_index as usize) else {
            return fail(format!(
                "constant of type {type_index}, which doesn't exist"
            ));
        };
        Ok(match kind.base {
            1 => cursor.u8()?.to_string(),
            2 => i8::from_le_bytes(cursor.array()?).to_string(),
            3 => u16::from_le_bytes(cursor.array()?).to_string(),
            4 => i16::from_le_bytes(cursor.array()?).to_string(),
            5 => cursor.u32()?.to_string(),
            6 => cursor.i32()?.to_string(),
            17 => i64::from_le_bytes(cursor.array()?).to_string(),
            29 => u64::from_le_bytes(cursor.array()?).to_string(),
            18 => quoted_char(&latin1(cursor.take(1)?)),
            20 => quoted_char(&visible(cursor.take(2)?)),
            7 => float(f32::from_le_bytes(cursor.array()?).into()),
            9 if self.is_64bit.is_none() => {
                return fail(
                    "an Extended constant takes 8 bytes in a 64-bit engine and 10 in a 32-bit one, \
                     and the engine of this file can't be read",
                );
            }
            9 if self.is_64bit == Some(false) => hex(cursor.take(10)?),
            8 | 9 => float(f64::from_le_bytes(cursor.array()?)),
            24 => currency(i64::from_le_bytes(cursor.array()?)),
            10 | 14 => quoted(&latin1(cursor.blob()?)),
            19 | 28 => {
                let units = cursor.u32()? as usize;
                quoted(&visible(cursor.take(units.saturating_mul(2))?))
            }
            23 => hex(cursor.take(kind.bits.div_ceil(8) as usize)?),
            21 => format!("proc_{}", cursor.u32()?),
            base => {
                let name = named(&TYPE_NAMES, base, "");
                return fail(format!("constant of type {name} isn't known"));
            }
        })
    }

    fn operand(&self, cursor: &mut Cursor<'a>) -> Result<String> {
        let variable = |number: u32| {
            if number < 0x4000_0000 {
                format!("G{number}")
            } else {
                format!("L{}", i64::from(number) - 0x6000_0000)
            }
        };
        Ok(match cursor.u8()? {
            0 => variable(cursor.u32()?),
            1 => {
                let kind = cursor.u32()?;
                format!("#{}", self.immediate(cursor, kind)?)
            }
            2 => format!("{}[{}]", variable(cursor.u32()?), cursor.u32()?),
            3 => format!("{}[{}]", variable(cursor.u32()?), variable(cursor.u32()?)),
            kind => return fail(format!("operand of kind {kind} isn't known")),
        })
    }

    /// Decodes one instruction into its text, which is empty for a NOP, and collects where it can jump to.
    fn instruction(&self, cursor: &mut Cursor<'a>, jumps: &mut Vec<i64>) -> Result<String> {
        // Jumps count from the end of the instruction.
        let mut target = |cursor: &Cursor, jump: i32| {
            let to = cursor.pos as i64 + i64::from(jump);
            jumps.push(to);
            format!("{}{:#x}", if to < 0 { "-" } else { "" }, to.unsigned_abs())
        };
        let op = cursor.u8()?;
        Ok(match op {
            0 => format!("{} := {}", self.operand(cursor)?, self.operand(cursor)?),
            1 => {
                let kind = cursor.u8()?;
                format!(
                    "{} {}= {}",
                    self.operand(cursor)?,
                    self.operator(&CALC, kind),
                    self.operand(cursor)?
                )
            }
            2 => format!("push {}", self.operand(cursor)?),
            3 => format!("pushvar {}", self.operand(cursor)?),
            4 => "pop".to_owned(),
            5 => format!("call {}", self.proc_name(cursor.u32()?)?),
            6 => {
                let jump = cursor.i32()?;
                format!("goto {}", target(cursor, jump))
            }
            7 | 8 => {
                let jump = cursor.i32()?;
                let condition = self.operand(cursor)?;
                format!(
                    "{} {condition} goto {}",
                    if op == 7 { "if" } else { "ifnot" },
                    target(cursor, jump)
                )
            }
            9 => "ret".to_owned(),
            10 => format!(
                "settype {} {}",
                self.operand(cursor)?,
                self.type_name(cursor.u32()?)
            ),
            11 => format!("pushtype {}", self.type_name(cursor.u32()?)),
            12 => {
                let kind = cursor.u8()?;
                let (to, left) = (self.operand(cursor)?, self.operand(cursor)?);
                format!(
                    "{to} := {left} {} {}",
                    self.operator(&COMPARE, kind),
                    self.operand(cursor)?
                )
            }
            13 => format!("callvar {}", self.operand(cursor)?),
            14 => format!(
                "setpointer {} {}",
                self.operand(cursor)?,
                self.operand(cursor)?
            ),
            15 => format!("boolnot {}", self.operand(cursor)?),
            16 => format!("negate {}", self.operand(cursor)?),
            17 => format!("setflag {} {}", self.operand(cursor)?, cursor.u8()?),
            18 => {
                let jump = cursor.i32()?;
                format!("flaggoto {}", target(cursor, jump))
            }
            19 => {
                let handlers = [cursor.u32()?, cursor.u32()?, cursor.u32()?, cursor.u32()?];
                for handler in handlers.into_iter().filter(|handler| *handler != u32::MAX) {
                    target(cursor, handler as i32);
                }
                let [finally, except, second, end] = handlers;
                format!("pushexception {finally} {except} {second} {end}")
            }
            20 => format!("popexception {}", cursor.u8()?),
            21 => format!("intnot {}", self.operand(cursor)?),
            22 => format!(
                "setcopypointer {} {}",
                self.operand(cursor)?,
                self.operand(cursor)?
            ),
            23 => format!("inc {}", self.operand(cursor)?),
            24 => format!("dec {}", self.operand(cursor)?),
            // Cm_PG and Cm_P2G drop one or two stack entries and jump. The compiler writes them for break and
            // continue inside a case, which keeps its selector on the stack.
            25 | 26 => {
                let jump = cursor.i32()?;
                format!(
                    "{} goto {}",
                    if op == 25 { "pop" } else { "pop2" },
                    target(cursor, jump)
                )
            }
            255 => String::new(),
            _ => return fail(format!("opcode {op} isn't known")),
        })
    }

    /// Prints a procedure and returns whether all of it was decoded. The interpreter jumps to any byte of the body, so a
    /// jump into the middle of an instruction runs code that this listing doesn't show. It stops with an error at a
    /// destination outside the body.
    fn disassemble(&self, offset: u32, size: u32, out: &mut Output) -> Result<bool> {
        let Some(body) = self.body_range(offset, size) else {
            out.line(&format!(
                "{offset:#06x}\tcan't decode further: procedure body is outside the bytecode"
            ))?;
            return Ok(false);
        };
        let mut cursor = Cursor::new(self.code.get(..body.end).unwrap_or_default(), body.start);
        let (mut starts, mut jumps, mut found) = (Vec::new(), Vec::new(), Vec::new());
        while cursor.pos < body.end {
            let start = cursor.pos;
            starts.push(start);
            let decoded = self.instruction(&mut cursor, &mut found);
            jumps.extend(
                found
                    .drain(..)
                    .filter_map(|to| Some((start, usize::try_from(to).ok()?))),
            );
            match decoded {
                Ok(line) if line.is_empty() => {}
                Ok(line) => out.line(&format!("{start:#06x}\t{line}"))?,
                Err(Error::Installer(reason)) => {
                    out.line(&format!("{start:#06x}\tcan't decode further: {reason}"))?;
                    return Ok(false);
                }
                Err(error) => return Err(error),
            }
        }
        jumps.retain(|(_, target)| body.contains(target) && starts.binary_search(target).is_err());
        for (start, target) in &jumps {
            out.line(&format!(
                "{start:#06x}\tgoes to {target:#x}, inside another instruction, so it runs code that isn't listed here"
            ))?;
        }
        Ok(jumps.is_empty())
    }
}

/// Prints the script and returns whether it was understood in full, or every selected procedure was.
pub fn disasm(setup: &Setup, wanted: Option<&str>, out: &mut Output) -> Result<bool> {
    let code = setup.code()?;
    if code.is_empty() {
        out.line("no [Code] section")?;
        return Ok(true);
    }
    if !code.starts_with(SCRIPT_ID) {
        return fail("not a compiled script, nothing to disassemble");
    }
    // The previews of 7.0 don't say it in the metadata.
    let is_64bit = setup.contents.code_is_64bit.or_else(|| {
        let found = engine::is_64bit(setup);
        if found.is_none() {
            // Only an Extended constant depends on it, and one of them ends the listing of its procedure.
            complain(
                TOOL,
                "the engine of this file can't be read, so it isn't known if the script is for 32 or 64 bits",
            );
        }
        found
    });
    let script = Script::parse(code, is_64bit)?;
    out.line(&format!("build\t{}", script.build))?;
    let absent = script.main == NO_MAIN || script.procs.is_empty();
    let main = if absent {
        "absent".to_owned()
    } else {
        script.proc_name(script.main)?
    };
    out.line(&format!(
        "procedures\t{}, main is {main}",
        script.procs.len()
    ))?;
    // This list is what the script can reach. Anything absent from it can't run.
    let numbered = || script.procs.iter().zip(0u32..);
    let external = numbered().filter(|(proc, _)| matches!(proc.body, Body::External { .. }));
    out.section("External", external.map(Ok), |out, (_, index)| {
        out.text(&format!("{index}\t{}", script.proc_name(index)?))
    })?;
    let variables = script.variables.iter().enumerate();
    out.section(
        "Variables",
        variables.map(Ok),
        |out, (index, (kind, name))| {
            out.text(&format!("G{index}\t{}", script.type_name(*kind)))?;
            if !name.is_empty() {
                out.column()?;
            }
            out.text(&escape(&latin1(name)))
        },
    )?;
    let folded = wanted.map(fold);
    let selected = |proc: &Proc| match &folded {
        None => true,
        Some(name) => {
            fold(&latin1(proc.name)) == *name
                || proc.events.iter().any(|event| fold(event) == *name)
        }
    };
    let (mut found, mut complete) = (false, true);
    // The compiler gives each procedure its own bytes, so more than this means that they overlap.
    let mut budget = code.len().saturating_mul(4);
    for (proc, index) in numbered().filter(|(proc, _)| selected(proc)) {
        let Body::Code { offset, size } = proc.body else {
            continue;
        };
        found = true;
        budget = match budget.checked_sub(size as usize) {
            Some(left) => left,
            None if script.body_range(offset, size).is_none() => budget,
            None => return fail("the procedures overlap, the listing stops here"),
        };
        let mut title = format!("[Procedure {index}]\t{}", script.proc_name(index)?);
        for event in &proc.events {
            title += &format!("\tevent {event}");
        }
        out.line(&title)?;
        complete &= script.disassemble(offset, size, out)?;
        out.line("")?;
    }
    if let Some(name) = wanted.filter(|_| !found) {
        return fail(format!("no procedure named {}", escape(name)));
    }
    let unknown = script.unknown.get();
    if unknown > 0 {
        complain(
            TOOL,
            &format!(
                "{unknown} operators or types aren't known, so the listing may be wrong. \
                 The ones without a name are shown by number"
            ),
        );
    }
    let runs = BUILDS.contains(&script.build);
    if !runs {
        complain(
            TOOL,
            &format!(
                "Setup only runs scripts of builds {} to {}, so this listing may be wrong",
                BUILDS.start,
                BUILDS.end - 1
            ),
        );
    }
    Ok(complete && unknown == 0 && runs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_script_has_a_limit() {
        let message = |size| match Script::parse(&vec![0; size], None) {
            Err(Error::Installer(message)) => message,
            _ => String::new(),
        };
        assert_eq!(message(MAX_SCRIPT), "not a compiled script");
        assert!(message(MAX_SCRIPT + 1).contains("is larger than any this tool reads"));
    }

    #[test]
    fn an_operator_without_a_name_has_its_number() {
        let code = [SCRIPT_ID, &[0; 24]].concat();
        let script = Script::parse(&code, None).unwrap();
        for (raw, text) in [
            (&[1, 9][..], "G0 xor= G0"),
            (&[1, 10], "G0 op_10= G0"),
            (&[12, 7], "G0 := G0 is G0"),
            (&[12, 8], "G0 := G0 op_8 G0"),
        ] {
            // Every operand is the first global variable.
            let raw = [raw, &[0; 15]].concat();
            let read = script.instruction(&mut Cursor::new(&raw, 0), &mut Vec::new());
            assert_eq!(read.unwrap(), text);
        }
        assert_eq!(script.unknown.get(), 2);
    }

    #[test]
    fn a_type_that_isnt_known_is_counted() {
        // The last one has a name, so the listing doesn't show its number.
        for (raw, unknown) in [
            (&[29][..], 0),
            (&[30], 1),
            (&[127], 1),
            (&[158, 1, 0, 0, 0, b'T'], 1),
        ] {
            let mut code = [SCRIPT_ID, &[0; 24], raw, &[0; 4]].concat();
            code[8] = 1;
            let script = Script::parse(&code, None).unwrap();
            assert_eq!(script.unknown.get(), unknown);
        }
    }

    #[test]
    fn constants_match_python() {
        assert_eq!(currency(-5), "-0.0005");
        assert_eq!(currency(123_400), "12.3400");
        assert_eq!(currency(i64::MIN), "-922337203685477.5808");
        assert_eq!(quoted_char("a"), "'a'");
        assert_eq!(quoted_char("'"), "\"'\"");
        assert_eq!(quoted_char("\u{1}"), "'\\\\u0001'");
    }
}
