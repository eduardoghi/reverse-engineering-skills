//! Listing of the bytecode, one line for each token.

use std::cell::Cell;
use std::fmt::{self, Write as _};
use std::io::Write;

use crate::ax::{LIBDAT_COM, PLUGIN_LOADED, Plugin, Script};
use crate::bytes::i32_at;
use crate::common::{float, quote};
use crate::error::Result;
use crate::mnemonics::Mnemonics;
use crate::output::Output;
use crate::text::Encoding;
use crate::tokens::{
    CLOSE, CLOSE_STRUCT, COM_FINFO_OFFSET, DLLCTRL, DLLFUNC, DNUM, FLAGS, INUM, LABEL, MARK,
    MODCMD, OMITTED, OPEN, OPEN_STRUCT, OPERATORS, References, STATEMENT, STRING, STRUCT, TYPES,
    Token, Tokens, VAR, WIDE,
};
use crate::validate::{Problem, check};

const STRUCT_TAG: i16 = -5;
const THISMOD: u32 = u32::MAX;

pub struct Disassembly<'s, 'a> {
    script: &'s Script<'a>,
    references: &'s References,
    mnemonics: Mnemonics,
    /// One bit for each word of CS, set where an instruction starts.
    starts: Vec<u64>,
    /// Offset of each instruction with a problem, in order.
    problems: Vec<(u32, Problem)>,
    unread: Unread,
}

/// What the listing can't tell, counted as its lines come out.
#[derive(Default)]
struct Unread {
    opcodes: Cell<u32>,
    references: Cell<u32>,
    of_plugins: Cell<u32>,
}

fn count(what: &Cell<u32>) {
    what.set(what.get() + 1);
}

fn counted(count: u32, noun: &str) -> String {
    let plural = if count == 1 { "" } else { "s" };
    format!("{count} {noun}{plural}")
}

impl<'s, 'a> Disassembly<'s, 'a> {
    pub fn new(
        script: &'s Script<'a>,
        references: &'s References,
        version: Option<usize>,
    ) -> Result<Self> {
        let mnemonics = Mnemonics::new(version, script.version)?;
        let mut tokens = Tokens::new(script.code).map_while(Result::ok).peekable();
        match tokens.peek() {
            None => return Err("AX has an empty CS segment".into()),
            Some(first) if !first.has(STATEMENT) => {
                return Err("the CS segment does not start with an instruction".into());
            }
            _ => {}
        }
        let mut starts = vec![0; script.code.len() / 128 + 1];
        let mut problems = Vec::new();
        // Statement flags still delimit the following instructions, whatever one of them contains.
        let mut operands = Vec::new();
        while let Some(head) = tokens.next() {
            let (word, bit) = start_bit(head.offset);
            if let Some(word) = starts.get_mut(word) {
                *word |= bit;
            }
            operands.clear();
            operands.extend(std::iter::from_fn(|| {
                tokens.next_if(|token| !token.has(STATEMENT))
            }));
            if let Err(problem) = check(&mnemonics, &head, &operands, tokens.peek()) {
                problems.push((head.offset, problem));
            }
        }
        Ok(Self {
            script,
            references,
            mnemonics,
            starts,
            problems,
            unread: Unread::default(),
        })
    }

    /// A note on the opcodes of plug-ins in the listing, once it is written.
    pub fn note(&self) -> Option<String> {
        let count = self.unread.of_plugins.get();
        (count > 0).then(|| {
            let opcodes = counted(count, "opcode");
            format!(
                "{opcodes} of plug-ins in the listing. Only the DLL of each plug-in tells what its \
                 opcodes do"
            )
        })
    }

    /// Fails if the listing marked anything, once it is written.
    pub fn finish(&self) -> Result<()> {
        let problems =
            counted(self.problems.len() as u32, "instruction") + " with operand problems";
        let [opcodes, references] = [
            (&self.unread.opcodes, "unknown opcode"),
            (&self.unread.references, "invalid reference"),
        ]
        .map(|(count, noun)| (count.get(), counted(count.get(), noun)));
        let found = [(self.problems.len() as u32, problems), opcodes, references];
        let found: Vec<_> = found.into_iter().filter(|(count, _)| *count > 0).collect();
        let Some(((_, last), others)) = found.split_last() else {
            return Ok(());
        };
        let others: Vec<_> = others.iter().map(|(_, text)| text.as_str()).collect();
        let and = if others.is_empty() { "" } else { " and " };
        let others = others.join(", ");
        Err(format!("the listing is incomplete, with {others}{and}{last}, marked in it").into())
    }

    /// Adds the mark of a reference that leads nowhere.
    fn invalid(&self, out: &mut String, mark: &str) -> fmt::Result {
        count(&self.unread.references);
        out.write_str(mark)
    }

    pub fn write(&self, encoding: Encoding, out: &mut Output<impl Write>) -> Result<()> {
        out.line(&format!(
            "HSP AX 0x{:04x} using {} mnemonics",
            self.script.version, self.mnemonics.versions
        ))?;
        out.line("CS byte offset  Header Value     Type       Flags and operand")?;
        // The same columns repeat in every line, so they are formatted once.
        let flags: [String; 16] = std::array::from_fn(|bits| {
            let set = (0..4).zip(FLAGS).filter(|(bit, _)| bits >> bit & 1 != 0);
            let set: Vec<_> = set.map(|(_, name)| name).collect();
            let set = if set.is_empty() {
                "-".to_owned()
            } else {
                set.join("|")
            };
            format!("{set:20}  ")
        });
        let types = TYPES.map(|name| format!("{name:9}  "));
        let mut line = String::new();
        let mut problems = self.problems.iter().peekable();
        let mut tokens = Tokens::new(self.script.code)
            .map_while(Result::ok)
            .peekable();
        while let Some(token) = tokens.next() {
            line.clear();
            push_hex(&mut line, token.offset, 8);
            line.push_str("        ");
            push_hex(&mut line, token.header.into(), 4);
            line.push_str("   ");
            if token.has(WIDE) {
                push_hex(&mut line, token.value, 8);
                line.push_str("  ");
            } else {
                push_hex(&mut line, token.value, 4);
                line.push_str("      ");
            }
            match types.get(usize::from(token.kind)) {
                Some(name) => line.push_str(name),
                // Writing to a String can't fail.
                None => _ = write!(line, "TYPE_{:03x}   ", token.kind),
            }
            line.extend(
                flags
                    .get(usize::from(token.header >> 12))
                    .map(String::as_str),
            );
            let _ = self.push_operand(&mut line, encoding, &token, tokens.peek());
            if let Some((_, problem)) = problems.next_if(|(offset, _)| *offset == token.offset) {
                let _ = write!(line, " [problem: {problem}]");
            }
            out.line(&line)?;
        }
        Ok(())
    }

    fn push_operand(
        &self,
        out: &mut String,
        encoding: Encoding,
        token: &Token,
        following: Option<&Token>,
    ) -> fmt::Result {
        let (kind, value) = (token.kind, token.value);
        match kind {
            MARK => match (OPERATORS.get(value as usize), value) {
                (Some(name), _) => out.write_str(name),
                (_, OPEN | CLOSE | OPEN_STRUCT | CLOSE_STRUCT | OMITTED) => {
                    out.write_char(char::from_u32(value).unwrap_or_default())
                }
                _ => {
                    count(&self.unread.opcodes);
                    write!(out, "unknown mark {value:#x}")
                }
            },
            VAR => {
                write!(out, "var[{value}]")?;
                if i64::from(value) >= i64::from(self.script.variables) {
                    self.invalid(out, " (invalid variable index)")?;
                }
                Ok(())
            }
            INUM => write!(out, "{}", value.cast_signed()),
            STRING => {
                write!(out, "DS+{value:#x} ")?;
                match self.references.literal(self.script, value) {
                    Some(text) => quote(out, &encoding.decode(text)),
                    None => self.invalid(out, "(invalid string reference)")?,
                }
                Ok(())
            }
            DNUM => {
                write!(out, "DS+{value:#x} ")?;
                let bytes = self.script.data.get(value as usize..);
                match bytes.and_then(<[u8]>::first_chunk) {
                    Some(bytes) => float(out, f64::from_le_bytes(*bytes)),
                    None => self.invalid(out, "(invalid double reference)")?,
                }
                Ok(())
            }
            STRUCT => self.push_structure(out, value),
            LABEL => self.push_label(out, value.into()),
            DLLFUNC | MODCMD => self.push_call(out, kind, value),
            DLLCTRL if value >= COM_FINFO_OFFSET => {
                self.push_call(out, kind, value - COM_FINFO_OFFSET)
            }
            _ => {
                match (self.mnemonics.get(kind, value), self.plugin(kind)) {
                    (Some(opcode), _) => out.push_str(&opcode.description),
                    (None, Some(plugin)) => {
                        count(&self.unread.of_plugins);
                        out.push_str("plug-in ");
                        self.push_name(out, plugin.library, "");
                        write!(out, " opcode {value:#x}")?;
                    }
                    (None, None) => {
                        count(&self.unread.opcodes);
                        write!(out, "unknown opcode {value:#x}")?;
                    }
                }
                if let Some(skip) = token.skip {
                    write!(out, " skip {skip} words -> ")?;
                    let end = i64::from(token.offset) + if token.has(WIDE) { 8 } else { 6 };
                    return self.push_target(out, end + i64::from(skip) * 2);
                }
                if token.is_jump()
                    && token.has(STATEMENT)
                    && following.is_some_and(|next| next.kind != LABEL && !next.has(STATEMENT))
                {
                    out.push_str(" (dynamic target)");
                }
                Ok(())
            }
        }
    }

    /// The plug-in whose opcodes have this type. The runtime gives each #regcmd the next one
    /// (Hsp3ExtAddPlugin in hsp3extlib.cpp).
    fn plugin(&self, kind: u16) -> Option<&Plugin> {
        let index = usize::from(kind).checked_sub(TYPES.len())?;
        let plugin = self.script.plugins.get(index)?;
        (plugin.flag == PLUGIN_LOADED).then_some(plugin)
    }

    fn push_target(&self, out: &mut String, offset: i64) -> fmt::Result {
        let is_start = u32::try_from(offset).is_ok_and(|offset| {
            let (word, bit) = start_bit(offset);
            self.starts.get(word).is_some_and(|word| word & bit != 0)
        });
        if is_start {
            return write!(out, "CS+0x{offset:08x}");
        }
        let sign = if offset < 0 { "-" } else { "" };
        let target = offset.unsigned_abs();
        self.invalid(out, &format!("invalid CS target {sign}{target:#x}"))
    }

    fn push_label(&self, out: &mut String, index: i64) -> fmt::Result {
        let labels = self.script.labels.as_chunks::<4>().0;
        match usize::try_from(index).ok().and_then(|at| labels.get(at)) {
            Some(words) => {
                write!(out, "OT[{index}] -> ")?;
                self.push_target(out, i64::from(i32_at(words, 0)) * 2)
            }
            None => self.invalid(out, &format!("OT[{index}] (invalid label index)")),
        }
    }

    fn push_structure(&self, out: &mut String, value: u32) -> fmt::Result {
        if value == THISMOD {
            return out.write_str("thismod");
        }
        write!(out, "MINFO[{value}] ")?;
        let Some(parameter) = self.script.parameters.get(value as usize) else {
            return self.invalid(out, "(invalid parameter index)");
        };
        let (kind, subid, offset) = (parameter.kind, parameter.subid, parameter.offset);
        if kind != STRUCT_TAG {
            return write!(out, "parameter type={kind} subid={subid} offset={offset}");
        }
        let function = usize::try_from(subid).ok();
        let function = function.and_then(|index| self.script.functions.get(index));
        match function.filter(|function| function.role() == Some("structure")) {
            Some(function) => {
                write!(out, "structure FINFO[{subid}] ")?;
                self.push_name(out, function.name, "");
                Ok(())
            }
            None => self.invalid(out, &format!("(invalid structure index FINFO[{subid}])")),
        }
    }

    /// Adds a name as a literal, or `missing` when the record leaves it out.
    fn push_name(&self, out: &mut String, index: i32, missing: &str) {
        match self.script.name(index) {
            Some(name) => quote(out, &name),
            None => out.push_str(missing),
        }
    }

    fn push_call(&self, out: &mut String, kind: u16, index: u32) -> fmt::Result {
        write!(out, "FINFO[{index}] ")?;
        let Some(function) = self.script.functions.get(index as usize) else {
            return self.invalid(out, "(invalid function index)");
        };
        let library = self.script.library(function);
        match (kind, library, function.role()) {
            (DLLFUNC, Some(library), _) if function.is_dll() => {
                out.push_str("DLL ");
                self.push_name(out, library.name, "<dynamic library>");
                out.push_str(" export ");
                self.push_name(out, function.name, "<dynamic export>");
                Ok(())
            }
            (MODCMD, _, Some(role @ ("command" | "function"))) => {
                write!(out, "module {role} ")?;
                self.push_name(out, function.name, "");
                out.push_str(" -> ");
                self.push_label(out, function.target.into())
            }
            (DLLCTRL, Some(library), _) if function.is_com() && library.flag == LIBDAT_COM => {
                let (iid, class) = self.script.com_interface(library);
                match function.target {
                    -1 => write!(out, "COM interface IID {{{iid}}}")?,
                    slot => write!(out, "COM vtable slot {slot} IID {{{iid}}}")?,
                }
                if let Some((kind, class)) = class {
                    write!(out, " {kind} ")?;
                    quote(out, &class);
                }
                Ok(())
            }
            _ => {
                let kind = TYPES.get(usize::from(kind)).copied().unwrap_or_default();
                self.invalid(out, &format!("(invalid function kind for {kind})"))
            }
        }
    }
}

/// Where the bit of an offset is in `starts`. Tokens and their targets are at whole words.
fn start_bit(offset: u32) -> (usize, u64) {
    (offset as usize / 128, 1 << (offset / 2 % 64))
}

/// Adds the last `digits` hexadecimal digits of the value.
fn push_hex(out: &mut String, value: u32, digits: u32) {
    for digit in (0..digits).rev() {
        out.push(char::from_digit(value >> (4 * digit) & 0xf, 16).unwrap_or_default());
    }
}
