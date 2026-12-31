//! The header and the properties of a GVAS save, printed as they are read.

use std::io::Write;

use crate::common::{float, quote};
use crate::cursor::{Cursor, Data};
use crate::error::{Error, Result, malformed, tried};
use crate::native::{Native, guid};
use crate::output::Output;
use crate::tag::{Tag, Versions};
use crate::text::{all_printable, escape, push};

/// Each level indents its lines further and uses stack.
const MAX_NESTING: usize = 512;
/// Text lists longer than this show only their count.
const MAX_LISTED_TEXTS: u64 = 16;
/// How much text a list shows in all.
const MAX_LIST_TEXT: usize = 16 << 20;
/// Structs that Unreal writes as a path and a sub path, with no tags. An empty one is the name None,
/// two names from UE 5.1, and an empty string. The first None ends the list and the rest is empty.
const SOFT_PATHS: [&str; 4] = [
    "SoftObjectPath",
    "SoftClassPath",
    "StringAssetReference",
    "StringClassReference",
];
const EMPTY_SOFT_PATH_RESTS: [&[u8]; 2] = [&[0; 4], b"\x05\0\0\0None\0\0\0\0\0"];

/// The properties of a save, listed down to `depth` levels of structs.
pub fn print(
    data: &mut impl Data,
    len: u64,
    depth: i64,
    out: &mut Output<impl Write>,
) -> Result<()> {
    let mut at = Cursor { pos: 0, end: len };
    let (header, versions) = header(&mut at, data)?;
    out.line(0, &header)?;
    if versions.has_extensions() {
        // What UObject writes before its properties, a set of flags and one byte for one of them.
        if at.u8(data)? & 2 != 0 {
            at.skip(1)?;
        }
    }
    let before = out.left();
    let mut listing = Listing {
        data: &mut *data,
        versions,
        out: &mut *out,
        line: String::new(),
        unreadable: 0,
        fields: 0,
    };
    let listed = listing.properties(&mut at, depth, 0, 0);
    let unreadable = listing.unreadable;
    if out.left() == before {
        // An empty list prints as an empty line.
        out.line(0, "")?;
    }
    listed?;
    after_the_list(at, data, out)?;
    if unreadable > 0 {
        return Err(Error::Fatal(format!(
            "the listing is incomplete, with {unreadable} of its values unreadable"
        )));
    }
    Ok(())
}

/// UObject::Serialize writes a 32-bit bool after the properties and, when it is 1, the GUID of the
/// object. Games can append their own data after the object, such as saved actors.
fn after_the_list(
    mut at: Cursor,
    data: &mut impl Data,
    out: &mut Output<impl Write>,
) -> Result<()> {
    let mut probe = at;
    let after = match tried(probe.u32(data))? {
        Some(0) => "the object GUID flag",
        Some(1) if probe.left() >= 16 => {
            let mut line = "object GUID ".to_owned();
            guid(&mut line, probe.take(data, 16)?);
            out.line(0, &line)?;
            "the object GUID"
        }
        _ => {
            probe = at;
            "the property list"
        }
    };
    at = probe;
    if at.left() > 0 {
        let line = format!("{} bytes after {after}, from offset {}", at.left(), at.pos);
        out.line(0, &line)?;
    }
    Ok(())
}

/// Reads the GVAS header. The save version says which fields there are: version 2 adds the custom
/// version block and version 3 a UE5 package version. Some games write a header that doesn't match,
/// so what follows decides where the version alone can't: a UE5 package version before an engine
/// version that isn't 4 or 5, and a version 2 or later save with a class name where the block
/// should be has none.
fn header(at: &mut Cursor, data: &mut impl Data) -> Result<(String, Versions)> {
    if at.take(data, 4)? != b"GVAS" {
        return Err(malformed!("no GVAS magic"));
    }
    let save_version = at.i32(data)?;
    let ue4 = at.i32(data)?;
    let mut line = format!("save version {save_version}, package version {ue4}");
    let mut ue5 = None;
    if save_version >= 3 || !matches!({ *at }.u16(data)?, 4 | 5) {
        let version = at.i32(data)?;
        push!(line, "/{version}");
        ue5 = Some(version);
    }
    let (major, minor, patch) = (at.u16(data)?, at.u16(data)?, at.u16(data)?);
    let changelist = at.u32(data)?;
    push!(line, ", engine {major}.{minor}.{patch}-{changelist} ");
    escape(&mut line, &at.name(data)?);
    let has_block = custom_block_follows(*at, data)?;
    if !has_block && save_version >= 2 && class_follows(*at, data)? {
        line.push_str(", no custom version block");
    } else {
        let mut count = 0;
        if has_block || save_version >= 2 {
            let format = at.i32(data)?;
            if format != 3 {
                return Err(malformed!(
                    "custom version format {format} isn't read, only format 3"
                ));
            }
            let declared = at.i32(data)?;
            count = u64::try_from(declared)
                .map_err(|_| malformed!("custom version count {declared}"))?;
            at.skip(20 * count)?;
        }
        push!(line, ", {count} custom versions");
    }
    line.push_str(", class ");
    escape(&mut line, &at.name(data)?);
    Ok((line, Versions { ue4, ue5 }))
}

/// Whether an FString holding a plausible class name starts at `at`. The custom version block that
/// can come instead starts with the format number 3, read as a 3-byte string whose characters
/// include a zero.
fn class_follows(mut at: Cursor, data: &mut impl Data) -> Result<bool> {
    let name = tried(at.name(data))?.unwrap_or_default();
    Ok(!name.is_empty() && all_printable(&name))
}

/// Whether a custom version block in format 3 starts at `at` and a class name follows it.
fn custom_block_follows(mut at: Cursor, data: &mut impl Data) -> Result<bool> {
    if at.left() < 8 || at.i32(data)? != 3 {
        return Ok(false);
    }
    let count = u64::try_from(at.i32(data)?).unwrap_or(u64::MAX);
    if count > at.left() / 20 {
        return Ok(false);
    }
    at.skip(20 * count)?;
    class_follows(at, data)
}

/// Whether a name and the type of a property start at `at`, which bytes that aren't a list don't
/// have.
fn tag_starts(mut at: Cursor, data: &mut impl Data) -> Result<bool> {
    if tried(at.name(data))?.is_none() {
        return Ok(false);
    }
    Ok(tried(at.name(data))?.is_some_and(|kind| kind.ends_with("Property")))
}

/// What the bytes of a value have besides what its own line shows.
enum Inside {
    /// Bytes that aren't read, which the line gives the number of.
    Unread,
    Nothing,
    /// A property list, and whether it is of a soft path.
    Fields(bool),
    /// Items that are property lists, and whether they are soft paths.
    Lists(u64, bool),
    /// Items of a struct in raw bytes, and the size of each.
    Raw(u64, Native, usize),
}

struct Listing<'a, D, W> {
    data: &'a mut D,
    versions: Versions,
    out: &'a mut Output<W>,
    /// The line being made, kept to use its memory again.
    line: String,
    /// How many times the listing only marks something as unreadable.
    unreadable: u64,
    /// How many tags were read, which shows that some bytes are a property list.
    fields: u64,
}

impl<D: Data, W: Write> Listing<'_, D, W> {
    /// Prints the properties up to the None that Unreal writes after every property list.
    fn properties(
        &mut self,
        at: &mut Cursor,
        depth: i64,
        indent: usize,
        level: usize,
    ) -> Result<()> {
        if level > MAX_NESTING {
            return Err(Error::Fatal(
                "the structs are nested too deep, pass a smaller --depth".to_owned(),
            ));
        }
        while at.left() > 0 {
            let start = *at;
            let tag = match Tag::read(at, self.data, self.versions) {
                Err(error @ Error::Malformed(_)) => {
                    self.fields += u64::from(tag_starts(start, self.data)?);
                    return Err(error);
                }
                tag => tag?,
            };
            let Some(tag) = tag else {
                return Ok(());
            };
            self.fields += u64::from(tag.kind.ends_with("Property"));
            let pos = at.pos;
            at.skip(tag.size)?;
            let value = Cursor { pos, end: at.pos };
            self.property(value, &tag, depth, indent, level)?;
        }
        let pos = at.pos;
        Err(malformed!(
            "the property list ends at byte {pos} without None"
        ))
    }

    /// Prints one property and, for structs and arrays of structs, their fields up to `depth`.
    fn property(
        &mut self,
        mut at: Cursor,
        tag: &Tag,
        depth: i64,
        indent: usize,
        level: usize,
    ) -> Result<()> {
        self.line.clear();
        escape(&mut self.line, &tag.name);
        if tag.index != 0 {
            push!(self.line, "[{}]", tag.index);
        }
        self.line.push('\t');
        escape(&mut self.line, &tag.kind);
        for name in [&tag.inner, &tag.value].into_iter().flatten() {
            self.line.push(' ');
            escape(&mut self.line, name);
        }
        push!(self.line, "\t{} bytes\t", tag.size);
        let value = self.line.len();
        let inside = match self.value(&mut at, tag, depth) {
            Err(Error::Malformed(reason)) => {
                self.line.truncate(value);
                push!(self.line, "(unreadable: {reason})");
                self.unreadable += 1;
                Inside::Unread
            }
            inside => inside?,
        };
        if self.line.len() == value {
            self.line.pop();
        }
        self.out.line(indent, &self.line)?;
        let after = match inside {
            Inside::Unread => return Ok(()),
            Inside::Nothing => "value",
            _ => "fields",
        };
        let soft = matches!(inside, Inside::Fields(true) | Inside::Lists(_, true));
        let fields = self.fields;
        let note = match self.inside(&mut at, inside, depth, indent, level) {
            // Unreal writes some structs in its own way, which doesn't read as a list. It is damaged
            // when the tag says that it is a list, or when one of its fields was read. The names in a soft
            // path can look like a field.
            Err(Error::Malformed(reason))
                if tag.binary == Some(false) || self.fields > fields && !soft =>
            {
                self.unreadable += 1;
                format!("(unreadable: {reason})")
            }
            Err(Error::Malformed(reason)) => format!("(not a tagged property list: {reason})"),
            Ok(()) if at.left() > 0 => {
                format!("({} bytes after the {after} aren't read)", at.left())
            }
            done => return done,
        };
        self.out.line(indent + 1, &note)
    }

    /// Appends the value to the line, and says what else it has.
    fn value(&mut self, at: &mut Cursor, tag: &Tag, depth: i64) -> Result<Inside> {
        let (data, line) = (&mut *self.data, &mut self.line);
        match tag.kind.as_str() {
            _ if tag.skipped => line.push_str("(skipped, it has no value)"),
            "BoolProperty" => push!(line, "{}", tag.truth),
            "IntProperty" => push!(line, "{}", at.i32(data)?),
            "UInt32Property" => push!(line, "{}", at.u32(data)?),
            "Int64Property" => push!(line, "{}", i64::from_le_bytes(at.array(data)?)),
            "UInt64Property" => push!(line, "{}", at.u64(data)?),
            "Int16Property" => push!(line, "{}", i16::from_le_bytes(at.array(data)?)),
            "UInt16Property" => push!(line, "{}", at.u16(data)?),
            "Int8Property" => push!(line, "{}", i8::from_le_bytes(at.array(data)?)),
            "FloatProperty" => float(line, f32::from_le_bytes(at.array(data)?).into()),
            "DoubleProperty" => float(line, f64::from_le_bytes(at.array(data)?)),
            "ByteProperty" if tag.inner.as_deref() == Some("None") => {
                push!(line, "{}", at.u8(data)?);
            }
            "StrProperty" | "NameProperty" | "EnumProperty" | "ByteProperty" => {
                quote(line, &at.text(data)?);
            }
            "ArrayProperty" => return self.array(at, tag, depth),
            "StructProperty" => {
                let name = tag.inner.as_deref().unwrap_or_default();
                match Native::find(name, tag.size) {
                    Some(native) if tag.binary != Some(false) => {
                        native.append(line, at.take(data, tag.size as usize)?);
                    }
                    _ if depth > 0 && tag.binary != Some(true) => {
                        return Ok(Inside::Fields(SOFT_PATHS.contains(&name)));
                    }
                    _ => return Ok(Inside::Unread),
                }
            }
            _ => return Ok(Inside::Unread),
        }
        Ok(Inside::Nothing)
    }

    fn array(&mut self, at: &mut Cursor, tag: &Tag, depth: i64) -> Result<Inside> {
        let (data, line) = (&mut *self.data, &mut self.line);
        let count = at.i32(data)?;
        let count = u64::try_from(count).map_err(|_| malformed!("array count {count}"))?;
        push!(line, "{count} items");
        match tag.inner.as_deref() {
            Some("StrProperty" | "NameProperty") if count <= MAX_LISTED_TEXTS => {
                let start = line.len();
                line.push_str(" [");
                for item in 0..count {
                    if item > 0 {
                        line.push_str(", ");
                    }
                    quote(line, &at.text(data)?);
                    if line.len() - start > MAX_LIST_TEXT {
                        return Err(malformed!("the texts take more than {MAX_LIST_TEXT} bytes"));
                    }
                }
                line.push(']');
                Ok(Inside::Nothing)
            }
            Some("StructProperty") if depth > 0 => self.structs(at, tag, count),
            _ => Ok(Inside::Unread),
        }
    }

    /// Finds out how the `count` structs of an array are written.
    fn structs(&mut self, at: &mut Cursor, tag: &Tag, count: u64) -> Result<Inside> {
        let mut size = at.left();
        let mut item = tag.item.clone();
        if !self.versions.has_complete_types() {
            // Unreal writes a tag that repeats the array's name before the items from package
            // version 500 on, but some games' saves leave it out, so look for it.
            let mut probe = *at;
            if tried(probe.name(self.data))?.as_ref() == Some(&tag.name)
                && tried(probe.name(self.data))?.as_deref() == Some("StructProperty")
                && let Some(inner) = Tag::read(at, self.data, self.versions)?
            {
                size = inner.size;
                item = inner.inner;
            }
        }
        let name = item.unwrap_or_default();
        if tag.binary == Some(false) || !Native::has(&name) {
            return Ok(match tag.binary {
                Some(true) => Inside::Unread,
                _ => Inside::Lists(count, SOFT_PATHS.contains(&name.as_str())),
            });
        }
        let each = size.checked_div(count).unwrap_or(0);
        match Native::find(&name, each) {
            Some(native) if each * count == size => Ok(Inside::Raw(count, native, each as usize)),
            None if count == 0 => Ok(Inside::Lists(0, false)),
            _ => Err(malformed!("{count} items of {name} in {size} bytes")),
        }
    }

    fn inside(
        &mut self,
        at: &mut Cursor,
        inside: Inside,
        depth: i64,
        indent: usize,
        level: usize,
    ) -> Result<()> {
        match inside {
            Inside::Unread | Inside::Nothing => {}
            Inside::Fields(soft) => {
                self.properties(at, depth - 1, indent + 1, level + 1)?;
                self.skip_soft_path(at, soft)?;
            }
            Inside::Raw(count, native, size) => {
                for item in 0..count {
                    self.line.clear();
                    push!(self.line, "[{item}]\t");
                    native.append(&mut self.line, at.take(self.data, size)?);
                    self.out.line(indent + 1, &self.line)?;
                }
            }
            Inside::Lists(count, soft) => {
                // Each item reads at least its closing None, so the reader always moves on and a
                // count larger than the bytes ends here instead of looping.
                for item in 0..count {
                    if at.left() == 0 {
                        self.unreadable += 1;
                        let short = format!(
                            "(unreadable: the array declares {count} items but its bytes end after {item})"
                        );
                        return self.out.line(indent + 1, &short);
                    }
                    self.line.clear();
                    push!(self.line, "[{item}]");
                    self.out.line(indent + 1, &self.line)?;
                    self.properties(at, depth - 1, indent + 2, level + 1)?;
                }
                self.skip_soft_path(at, soft)?;
            }
        }
        Ok(())
    }

    /// Goes past what is left of an empty soft path, which has nothing to report.
    fn skip_soft_path(&mut self, at: &mut Cursor, soft: bool) -> Result<()> {
        let left = at.left();
        for rest in EMPTY_SOFT_PATH_RESTS {
            if soft && rest.len() as u64 == left && { *at }.take(self.data, rest.len())? == rest {
                at.skip(left)?;
            }
        }
        Ok(())
    }
}
