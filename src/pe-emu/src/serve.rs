//! Answers requests, one JSON object per line in each direction.
//!
//! A request never ends the session. While the emulated code waits for a handler of the client, the same loop
//! answers the requests of that handler, except those that would go back in time under it.

use std::io::{self, BufRead, Read, Write};

use serde_json::{Map, Value, json};

use crate::emu::{Emu, MAX_READ, Target};
use crate::live::CodeFrom;
use crate::run::{Arg, Call, Conv, Listed, Ret, Returned};
use crate::{Error, Result};

/// As many bytes as a read, in hexadecimal, and the request around them.
const MAX_LINE: u64 = 2 * MAX_READ + (1 << 20);
/// Values in a request, since each one can take hundreds of times the memory of its text.
const MAX_VALUES: usize = 1 << 20;
const MAX_CHANGES: u64 = 100_000;

/// The fields of a request. Each one is taken once, and what is left at the end is a mistake of the client.
struct Fields(Map<String, Value>);

/// What answers the calls to a replaced function.
enum Answer {
    Handler(u64, Ret),
    /// A built-in function, which knows the kind of its result.
    Builtin(String),
}

fn refused<T>(text: String) -> Result<T> {
    Err(Error::Refused(text))
}

impl Fields {
    fn parse(line: &[u8]) -> Result<Self> {
        // Every value but the first one comes after one of these
        let before_value = |b: &&u8| matches!(**b, b',' | b'[' | b'{');
        if line.iter().filter(before_value).count() > MAX_VALUES {
            return refused(format!(
                "a request has at most {MAX_VALUES} values, send its cases in parts"
            ));
        }
        match serde_json::from_slice(line) {
            Ok(Value::Object(fields)) => Ok(Self(fields)),
            Ok(_) => refused("a request is a JSON object".into()),
            Err(e) => refused(format!("the request is not valid JSON, {e}")),
        }
    }

    fn take<T>(
        &mut self,
        name: &str,
        kind: &str,
        read: impl Fn(&Value) -> Option<T>,
    ) -> Result<Option<T>> {
        match self.0.remove(name) {
            None | Some(Value::Null) => Ok(None),
            Some(value) => match read(&value) {
                Some(value) => Ok(Some(value)),
                None => refused(format!("{name} is not {kind}")),
            },
        }
    }

    /// An address or a value, where a negative number means its two's complement.
    fn word(&mut self, name: &str) -> Result<Option<u64>> {
        self.take(name, "an integer of 64 bits", word)
    }

    fn address(&mut self, name: &str) -> Result<u64> {
        required(name, self.word(name)?)
    }

    /// An address, as a number or as a text that stands for one.
    fn place(&mut self, emu: &Emu) -> Result<u64> {
        let read = |v: &Value| match v.as_str() {
            Some(text) => Some(emu.address(text)),
            None => word(v).map(Ok),
        };
        required("addr", self.take("addr", "an address or a name", read)?)?
    }

    /// The function to replace.
    fn target(&mut self, emu: &Emu) -> Result<Target> {
        let field = if self.0.contains_key("target") {
            "target"
        } else {
            "addr"
        };
        let read = |v: &Value| match v.as_str() {
            Some(text) => Some(emu.target(text)),
            None => word(v).map(|at| Ok(at.into())),
        };
        required("target", self.take(field, "an address or a name", read)?)?
    }

    fn count(&mut self, name: &str) -> Result<Option<u64>> {
        self.take(name, "a positive integer", Value::as_u64)
    }

    fn text(&mut self, name: &str) -> Result<Option<String>> {
        self.take(name, "a text", |v| v.as_str().map(String::from))
    }

    fn flag(&mut self, name: &str) -> Result<bool> {
        Ok(self
            .take(name, "true or false", Value::as_bool)?
            .unwrap_or(false))
    }

    fn ret(&mut self) -> Result<Ret> {
        let ret = self.take("ret", Ret::NAMES, |v| Ret::parse(v.as_str()?))?;
        Ok(ret.unwrap_or(Ret::Int))
    }

    fn answer(&mut self) -> Result<Answer> {
        match (self.count("handler")?, self.text("builtin")?) {
            (Some(handler), None) => Ok(Answer::Handler(handler, self.ret()?)),
            (None, Some(name)) => Ok(Answer::Builtin(name)),
            _ => refused("this takes either a handler or the name of a built-in function".into()),
        }
    }

    fn pops(&mut self) -> Result<Option<u16>> {
        self.take("pops", "a number of bytes up to 65535", |v| {
            v.as_u64()?.try_into().ok()
        })
    }

    fn bytes(&mut self, name: &str) -> Result<Vec<u8>> {
        required(
            name,
            self.take(name, "bytes in hexadecimal", |v| from_hex(v.as_str()?))?,
        )
    }

    fn done(self) -> Result<()> {
        match self.0.keys().next() {
            None => Ok(()),
            Some(name) => refused(format!("this request has no field called {name}")),
        }
    }
}

fn required<T>(name: &str, value: Option<T>) -> Result<T> {
    value.ok_or_else(|| Error::Refused(format!("{name} is missing")))
}

fn word(value: &Value) -> Option<u64> {
    value
        .as_u64()
        .or_else(|| value.as_i64().map(i64::cast_unsigned))
}

fn from_hex(text: &str) -> Option<Vec<u8>> {
    let digit = |b: u8| char::from(b).to_digit(16);
    let (pairs, rest) = text.as_bytes().as_chunks::<2>();
    let bytes = pairs
        .iter()
        .map(|[high, low]| Some((digit(*high)? << 4 | digit(*low)?) as u8));
    if rest.is_empty() {
        bytes.collect()
    } else {
        None
    }
}

fn to_hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let digit = |n: u8| char::from(DIGITS[usize::from(n & 0xF)]);
    bytes
        .iter()
        .flat_map(|b| [digit(b >> 4), digit(*b)])
        .collect()
}

/// `[[kind, value], ...]`, where a float is its bits.
fn arguments(value: &Value) -> Option<Vec<Arg>> {
    let argument = |pair: &Value| {
        let [kind, value] = pair.as_array()?.as_slice() else {
            return None;
        };
        let value = word(value)?;
        Some(match kind.as_str()? {
            "int" => Arg::Int(value),
            "i64" => Arg::I64(value),
            "f32" => Arg::F32(value.try_into().ok()?),
            "f64" => Arg::F64(value),
            _ => return None,
        })
    };
    value.as_array()?.iter().map(argument).collect()
}

const ARGUMENTS: &str = "a list of [kind, value], where kind is int, i64, f32 or f64";

/// A result as a number, negative when its type has a sign.
fn number(ret: Ret, value: u64) -> Value {
    if ret.is_signed() {
        value.cast_signed().into()
    } else {
        value.into()
    }
}

/// An object that keeps the order of its fields, unlike `Value`.
fn ordered<'a>(name: &str, fields: impl Iterator<Item = (&'a str, u64)>) -> String {
    let fields: Vec<_> = fields
        .map(|(name, at)| format!("{}:{at}", Value::from(name)))
        .collect();
    format!("{{\"{name}\":{{{}}}}}", fields.join(","))
}

struct Session<'a> {
    input: &'a mut dyn BufRead,
    output: &'a mut dyn Write,
    /// The input ended while a handler was waiting.
    ended: bool,
}

/// Serves the requests of the input until it ends. To end while a handler is waiting is an error, since its request
/// gets no reply.
pub fn serve(emu: &mut Emu, input: &mut dyn BufRead, output: &mut dyn Write) -> Result<()> {
    let mut session = Session {
        input,
        output,
        ended: false,
    };
    let mut hello = json!({
        "protocol": 1,
        "x64": emu.x64(),
        "base": emu.base(),
        "size": emu.size(),
        "teb": emu.teb(),
        "heap": emu.heap(),
    });
    if let Some(pid) = emu.pid() {
        hello["pid"] = pid.into();
    }
    session.send(&hello.to_string())?;
    while let Some(line) = session.line()? {
        let reply = line.and_then(|line| session.answer(emu, Fields::parse(&line)?));
        if session.ended {
            return refused(
                "the input ended inside a handler, so the last request has no reply".into(),
            );
        }
        session.reply(reply)?;
    }
    Ok(())
}

impl Session<'_> {
    fn send(&mut self, line: &str) -> io::Result<()> {
        self.output.write_all(line.as_bytes())?;
        self.output.write_all(b"\n")?;
        self.output.flush()
    }

    fn reply(&mut self, reply: Result<String>) -> Result<()> {
        let line = match reply {
            Ok(line) => line,
            Err(e @ Error::Io(_)) => return Err(e),
            Err(e) => json!({ failure(&e): e.to_string() }).to_string(),
        };
        Ok(self.send(&line)?)
    }

    /// The next line, `None` at the end of the input. A line that is too long is skipped, and is one bad request.
    fn line(&mut self) -> io::Result<Option<Result<Vec<u8>>>> {
        let mut line = Vec::new();
        (&mut *self.input)
            .take(MAX_LINE + 1)
            .read_until(b'\n', &mut line)?;
        if line.is_empty() {
            return Ok(None);
        }
        if line.len() as u64 <= MAX_LINE || line.ends_with(b"\n") {
            return Ok(Some(Ok(line)));
        }
        loop {
            line.clear();
            (&mut *self.input)
                .take(1 << 16)
                .read_until(b'\n', &mut line)?;
            if line.is_empty() || line.ends_with(b"\n") {
                let text = format!("a request takes at most {} MiB", MAX_LINE >> 20);
                return Ok(Some(refused(text)));
            }
        }
    }

    fn answer(&mut self, emu: &mut Emu, mut fields: Fields) -> Result<String> {
        let op = required("op", fields.text("op")?)?;
        match op.as_str() {
            "call" => self.call(emu, fields),
            "calls" => self.calls(emu, fields),
            "restore" => {
                let id = fields.address("id")?;
                fields.done()?;
                emu.restore(id).map(|()| "{}".into())
            }
            "return" | "fail" => refused("no handler is running".into()),
            op => simple(emu, op, fields),
        }
    }

    /// Asks the client to do the work of a replaced function, and serves it until it is done.
    fn handle(&mut self, emu: &mut Emu, handler: u64, sp: u64) -> Result<u64> {
        let regs: Map<_, _> = emu
            .argument_registers()
            .into_iter()
            .map(|(n, v)| (n.into(), v.into()))
            .collect();
        self.send(&json!({ "handler": handler, "sp": sp, "regs": regs }).to_string())?;
        loop {
            let Some(line) = self.line()? else {
                self.ended = true;
                return Err(io::Error::from(io::ErrorKind::UnexpectedEof).into());
            };
            let reply = line.and_then(|line| {
                let mut fields = Fields::parse(&line)?;
                let op = required("op", fields.text("op")?)?;
                Ok((op, fields))
            });
            let reply = match reply {
                Err(e) => Err(e),
                Ok((op, mut fields)) => match op.as_str() {
                    // These two always end the handler, so that both sides agree on whose turn it is
                    "return" => {
                        let value = fields
                            .address("value")
                            .and_then(|value| fields.done().map(|()| value));
                        return value.map_err(|e| {
                            Error::Fault(format!("handler {handler} gave no result, {e}"))
                        });
                    }
                    "fail" => {
                        let message = fields.text("message").ok().flatten();
                        return Err(Error::Fault(
                            message.unwrap_or_else(|| format!("handler {handler} failed")),
                        ));
                    }
                    "call" => self.call(emu, fields),
                    "calls" | "restore" => {
                        refused(format!("{op} can't be used while a handler is running"))
                    }
                    op => simple(emu, op, fields),
                },
            };
            self.reply(reply)?;
        }
    }

    fn call(&mut self, emu: &mut Emu, mut fields: Fields) -> Result<String> {
        let args = fields
            .take("args", ARGUMENTS, arguments)?
            .unwrap_or_default();
        let (trace, reads) = (fields.flag("trace")?, fields.flag("reads")?);
        let call = Call {
            trace,
            reads,
            args: &args,
            ..common(emu, &mut fields)?
        };
        fields.done()?;
        let returned = emu.call(&call, &mut |emu, handler, sp| self.handle(emu, handler, sp))?;
        Ok(described(call.ret, returned).to_string())
    }

    fn calls(&mut self, emu: &mut Emu, mut fields: Fields) -> Result<String> {
        let read = |v: &Value| {
            v.as_array()?
                .iter()
                .map(arguments)
                .collect::<Option<Vec<_>>>()
        };
        let cases = fields.take("cases", "a list of lists of arguments", read)?;
        let cases = required("cases", cases)?;
        let restore = fields.word("restore")?;
        let common = common(emu, &mut fields)?;
        fields.done()?;
        let mut values = Vec::with_capacity(cases.len());
        for (index, args) in cases.iter().enumerate() {
            if let Some(id) = restore {
                emu.restore(id)?;
            }
            let call = Call { args, ..common };
            match emu.call(&call, &mut |emu, handler, sp| self.handle(emu, handler, sp)) {
                Ok(returned) => values.push(number(call.ret, returned.value)),
                Err(e @ Error::Io(_)) => return Err(e),
                Err(e) => {
                    let reply =
                        json!({ "values": values, failure(&e): e.to_string(), "case": index });
                    return Ok(reply.to_string());
                }
            }
        }
        Ok(json!({ "values": values }).to_string())
    }
}

/// The field of a reply that says why there is no result.
fn failure(e: &Error) -> &'static str {
    match e {
        Error::Fault(_) => "fault",
        _ => "error",
    }
}

/// The fields that `call` and `calls` share.
fn common(emu: &Emu, fields: &mut Fields) -> Result<Call<'static>> {
    let conv = "cdecl, stdcall, thiscall, fastcall or borland";
    let seconds = |v: &Value| v.as_f64().filter(|s| *s >= 0.0);
    Ok(Call {
        addr: fields.place(emu)?,
        this: fields.word("this")?,
        args: &[],
        conv: fields.take("conv", conv, |v| Conv::parse(v.as_str()?))?,
        ret: fields.ret()?,
        instructions: fields
            .count("instructions")?
            .unwrap_or(emu.limits().instructions),
        seconds: fields
            .take("seconds", "a number of seconds", seconds)?
            .unwrap_or(emu.limits().seconds),
        trace: false,
        reads: false,
    })
}

fn described(ret: Ret, returned: Returned) -> Value {
    let Returned {
        value,
        instructions,
        trace,
        reads,
    } = returned;
    let mut reply = json!({ "value": number(ret, value), "instructions": instructions });
    if let Some(Listed { entries, cut, .. }) = trace {
        reply["trace"] = entries.into();
        reply["trace_cut"] = cut.into();
    }
    if let Some(Listed { entries, cut, .. }) = reads {
        reply["reads"] = entries
            .into_iter()
            .map(|(at, size)| json!([at, size]))
            .collect();
        reply["reads_cut"] = cut.into();
    }
    reply
}

/// The requests that need nothing but the emulator, which a handler can send as well.
fn simple(emu: &mut Emu, op: &str, mut fields: Fields) -> Result<String> {
    let reply = match op {
        "read" => {
            let (at, size) = (fields.place(emu)?, required("size", fields.count("size")?)?);
            fields.done()?;
            json!({ "data": to_hex(&emu.bring_and_read(at, size)?) })
        }
        "write" | "patch" => {
            let (at, data) = (fields.place(emu)?, fields.bytes("data")?);
            fields.done()?;
            emu.write(at, &data)?;
            json!({})
        }
        "unlock" => {
            let (at, size) = (fields.place(emu)?, required("size", fields.count("size")?)?);
            fields.done()?;
            emu.unlock(at, size)?;
            json!({})
        }
        "alloc" => {
            let size = required("size", fields.count("size")?)?;
            let (name, align) = (fields.text("name")?, fields.count("align")?.unwrap_or(16));
            fields.done()?;
            json!({ "addr": emu.alloc(size, name.as_deref(), align)? })
        }
        "label" => {
            let (at, size) = (fields.place(emu)?, required("size", fields.count("size")?)?);
            let name = required("name", fields.text("name")?)?;
            fields.done()?;
            emu.label(at, size, &name)?;
            json!({ "addr": at })
        }
        "stub" => {
            let (target, value) = (fields.target(emu)?, fields.address("value")?);
            let (ret, pops) = (fields.ret()?, fields.pops()?);
            fields.done()?;
            emu.stub(target, value, ret, pops)?;
            json!({})
        }
        "stub_calls" => {
            let target = fields.target(emu)?;
            fields.done()?;
            json!({ "count": emu.stub_calls(target)? })
        }
        "on" => {
            let (target, answer, pops) = (fields.target(emu)?, fields.answer()?, fields.pops()?);
            fields.done()?;
            match answer {
                Answer::Handler(handler, ret) => emu.on(target, handler, ret, pops)?,
                Answer::Builtin(name) => emu.on_builtin(target, &name, pops)?,
            }
            json!({})
        }
        "callback" => {
            let (answer, pops) = (fields.answer()?, fields.pops()?);
            fields.done()?;
            json!({ "addr": match answer {
                Answer::Handler(handler, ret) => emu.callback(handler, ret, pops.unwrap_or(0))?,
                Answer::Builtin(name) => emu.builtin(&name, pops)?,
            } })
        }
        "snapshot" => {
            fields.done()?;
            json!({ "id": emu.snapshot()? })
        }
        "forget" => {
            let id = fields.address("id")?;
            fields.done()?;
            emu.forget(id)?;
            json!({})
        }
        "changes" => {
            let id = fields.address("id")?;
            let limit = fields.count("limit")?.unwrap_or(40).min(MAX_CHANGES);
            fields.done()?;
            let (changes, more) = emu.changes(id, limit as usize)?;
            let changes: Vec<_> = changes
                .iter()
                .map(|c| json!([c.at, to_hex(&c.old), to_hex(&c.new)]))
                .collect();
            json!({ "changes": changes, "more": more })
        }
        "use_code" => {
            let which = fields.take("which", "file or live", |v| CodeFrom::parse(v.as_str()?))?;
            fields.done()?;
            emu.use_code(required("which", which)?)?;
            json!({})
        }
        "code_changes" => {
            let limit = fields.count("limit")?.unwrap_or(1000).min(MAX_CHANGES);
            fields.done()?;
            let found = emu.code_changes(limit as usize)?;
            let changes: Vec<_> = found
                .changes
                .iter()
                .map(|c| json!([c.at, to_hex(&c.file), to_hex(&c.memory)]))
                .collect();
            let jumps = found
                .changes
                .iter()
                .filter_map(|c| Some((c.at, c.jump.as_ref()?)));
            let targets: Vec<_> = jumps
                .map(|(at, jump)| json!([at, jump.to, emu.jump_place(jump)]))
                .collect();
            let unread: Vec<_> = found
                .unread
                .iter()
                .map(|r| json!([r.start, r.end - r.start]))
                .collect();
            json!({ "changes": changes, "targets": targets, "unread": unread, "more": found.more })
        }
        "where" => {
            let at = fields.place(emu)?;
            fields.done()?;
            json!({ "text": emu.place_name(at) })
        }
        "names" => {
            fields.done()?;
            json!({ "names": emu.names() })
        }
        "imports" => {
            fields.done()?;
            let imports = emu.import_names();
            return Ok(ordered(
                "imports",
                imports.iter().map(|(name, at)| (name.as_str(), *at)),
            ));
        }
        _ => return refused(format!("there is no request called {op}")),
    };
    Ok(reply.to_string())
}
