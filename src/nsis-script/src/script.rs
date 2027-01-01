//! The instructions and texts of an unpacked header, as the installer reads them.

use std::cell::Cell;
use std::collections::HashMap;
use std::io;
use std::rc::Rc;

use crate::actions::Field;
use crate::header::{
    Build, CALLBACKS_AT, COMMON_HEADER, ENTRY_SIZE, PAGE_CODE, PAGE_SIZE, SECTION_CODE,
    SECTION_NAME, SELF_COPY_AT, block, i32_at, refuse, u16_at, u32_at,
};
use crate::text::Text;

const PAGES: usize = 0;
const SECTIONS: usize = 1;
const ENTRIES: usize = 2;
const STRINGS: usize = 3;
const LANGUAGES: usize = 4;
const COLORS: usize = 5;
/// The colors of a control, where the installer keeps the brush that it makes for them (Ui.c).
const COLORS_SIZE: usize = 24;
/// Where a page keeps the number of its procedure, which the installer picks from a table.
const PAGE_KIND: usize = 4;
const PAGE_KINDS: u32 = 7;
const RETURN: u32 = 1;
/// NSIS_MAX_STRLEN of the official build with the shortest strings, in characters.
const SHORTEST_LIMIT: usize = 1024;
/// The common header keeps the size of one language table after the block table, the root and names of InstallDirRegKey
/// and five colors. A table is the LANGID, the offset of its dialogs, the right-to-left flag, then the offset of each
/// language string (set_language in Ui.c).
const LANGTABLE_SIZE_AT: usize = 100;
const LANGTABLE_TOP: usize = 10;
/// A LANGID has 16 bits, and makensis writes one table for each language.
const MAX_LANGUAGES: usize = 1 << 16;

/// Limits of this tool, which reads hostile files, on what language strings add to one text, their nesting, which also
/// stops a loop, the work on texts and the characters it keeps resolved. Lookups and decodes cost work even when they
/// yield no text.
const MAX_EXPANDED: usize = 8192;
const MAX_NESTING: usize = 16;
pub const MAX_WORK: u64 = 8 << 20;
const MAX_CACHED: usize = 2 << 20;
const MAX_CACHE_ENTRIES: usize = 16384;

const LANG_CODE: u16 = 1;
const SHELL_CODE: u16 = 2;
const VAR_CODE: u16 = 3;
const SKIP_CODE: u16 = 4;
const VARIABLES: [&str; 12] = [
    "$CMDLINE",
    "$INSTDIR",
    "$OUTDIR",
    "$EXEDIR",
    "$LANGUAGE",
    "$TEMP",
    "$PLUGINSDIR",
    "$EXEPATH",
    "$EXEFILE",
    "$HWNDPARENT",
    "$_CLICK",
    "$_OUTDIR",
];

/// Text processing reached MAX_WORK.
#[derive(Debug)]
pub struct OutOfWork;

/// A parameter as printed, with how many of its characters are known, which are the ones that the file stores, language
/// strings included. The length of variables and shell folders is only known when the installer runs.
#[derive(Default)]
pub struct Parameter {
    pub text: Text,
    pub known: usize,
}

/// A text while it is put together, in one language or without one.
#[derive(Default)]
struct Expansion {
    language: Option<usize>,
    /// The language strings that the current text is inside of.
    nested: Vec<usize>,
    /// How many characters language strings added.
    added: usize,
    used_language: bool,
    result: Parameter,
}

impl Expansion {
    /// Whether language strings added all they can.
    fn is_full(&self) -> bool {
        self.added >= MAX_EXPANDED
    }
}

/// An instruction, with the number that its opcode has in the standard distribution.
#[derive(Debug)]
pub struct Entry {
    pub opcode: i64,
    pub parameters: [i32; 6],
}

/// LogText, which only a build with NSIS_CONFIG_LOG has, as opcode 63, gets a number here that no file can have, and so does
/// what an uninstaller does before its instructions.
pub const LOG_TEXT: i64 = 1 << 32;
pub const SELF_COPY: i64 = LOG_TEXT + 1;
const SECTION_SET: i64 = 63;

pub struct Script {
    header: Vec<u8>,
    entries: usize,
    entry_count: usize,
    strings: usize,
    /// The size of the string table in bytes, and in characters.
    strings_size: usize,
    units: usize,
    languages: usize,
    language_count: usize,
    language_size: usize,
    /// The size of a section that the blocks imply, or 0 without sections.
    pub section_size: usize,
    /// How many sets of colors the header has room for after the language tables.
    colors: usize,
    pub build: Build,
    /// Whether the installer can reach code or texts that the header doesn't declare.
    pub hidden: bool,
    /// Whether a language string was left out of a text.
    pub cut: bool,
    /// How many instructions jump to an address that a variable holds.
    pub indirect: usize,
    resolved: HashMap<(i32, bool), Rc<Parameter>>,
    cached: usize,
    work: u64,
}

impl Script {
    pub fn new(header: Vec<u8>, build: Build) -> io::Result<Self> {
        if header.len() < COMMON_HEADER {
            return refuse("header is too short");
        }
        let place = |index| {
            block(&header, index).map_or((0, 0), |(at, count)| (at as usize, count as usize))
        };
        let (entries, entry_count) = place(ENTRIES);
        let (strings, (languages, language_count)) = (place(STRINGS).0, place(LANGUAGES));
        let Some(table) = header.get(strings..languages) else {
            return refuse("string table is out of place");
        };
        if entries as u64 + entry_count as u64 * ENTRY_SIZE as u64 > header.len() as u64 {
            return refuse("entries run past the end of the header");
        }
        if !table.starts_with(&[0, 0]) {
            return refuse("this is an ANSI installer, only Unicode ones can be read");
        }
        let (strings_size, units) = (table.len(), table.len() / 2);
        let (sections, section_count) = place(SECTIONS);
        let language_size = u32_at(&header, LANGTABLE_SIZE_AT).unwrap_or(0) as usize;
        let tables_end = languages as u64 + language_count as u64 * language_size as u64;
        let listed = language_count <= MAX_LANGUAGES
            && language_size >= LANGTABLE_TOP
            && (language_size - LANGTABLE_TOP).is_multiple_of(4)
            && tables_end <= header.len() as u64;
        let (colors, _) = place(COLORS);
        let room = header.len().saturating_sub(colors);
        Ok(Script {
            entries,
            entry_count,
            strings,
            strings_size,
            units,
            languages,
            language_count: if listed { language_count } else { 0 },
            language_size,
            section_size: entries
                .saturating_sub(sections)
                .checked_div(section_count)
                .unwrap_or(0),
            colors: if colors as u64 >= tables_end {
                room / COLORS_SIZE
            } else {
                0
            },
            build,
            hidden: unlisted_code(&header).unwrap_or(true) || (!listed && language_count > 0),
            cut: false,
            indirect: 0,
            header,
            resolved: HashMap::new(),
            cached: 0,
            work: 0,
        })
    }

    pub fn len(&self) -> usize {
        self.entry_count
    }

    /// Whether a text has the codes of the Unicode fork of NSIS 2, which keeps a variable or a language string after U+E001 or
    /// U+E003, with a value whose bytes have the top bit.
    pub fn has_codes_of_the_fork(&self) -> bool {
        let table = self.header.get(self.strings..self.languages);
        let mut texts = table.unwrap_or(&[]).windows(4).step_by(2);
        texts.any(|text| matches!(*text, [1 | 3, 0xe0, 0x80..=0xff, 0x80..=0xff]))
    }

    pub fn entry(&self, index: usize) -> Entry {
        let at = self.entries + index * ENTRY_SIZE;
        let field = |field| i32_at(&self.header, at + 4 * field).unwrap_or(0);
        let opcode = match field(0).into() {
            SECTION_SET if self.build.logs => LOG_TEXT,
            opcode if self.build.logs && opcode > SECTION_SET => opcode - 1,
            opcode => opcode,
        };
        let parameters = std::array::from_fn(|parameter| field(1 + parameter));
        Entry { opcode, parameters }
    }

    /// The copy that an uninstaller makes of itself and the command that it runs then, before any instruction (Main.c).
    pub fn self_copy(&self) -> Entry {
        let field = |at| i32_at(&self.header, at).unwrap_or(0);
        Entry {
            opcode: SELF_COPY,
            parameters: [field(SELF_COPY_AT), field(SELF_COPY_AT + 4), 0, 0, 0, 0],
        }
    }

    /// The number of variables, instructions and so on is only as good as the header says, and this marks an instruction
    /// that reaches past it.
    pub fn check(&mut self, entry: &Entry) {
        let (opcode, [p0, p1, p2, p3, p4, p5]) = (entry.opcode, entry.parameters);
        let colors = usize::try_from(p1).unwrap_or(usize::MAX);
        // Parameters that hold the address of an instruction plus one, where a jump or a call goes. A negative one is the
        // variable that holds it.
        let targets: &[i32] = match opcode {
            2 | 5 => &[p0],
            12 | 34 => &[p1, p2],
            14 => &[p0, p1],
            22 => &[p3, p5],
            26 => &[p2, p3],
            28 => &[p2, p3, p4],
            _ => &[],
        };
        // The variables that an instruction writes. Some take a negative one for none.
        let variables: &[i32] = match opcode {
            15 | 18 | 19 | 24 | 25 | 27 | 29 | 30 | 35 | 38 | 49 | 52 | 53 | 55 | 60 => &[p0],
            // Pop, which shares its opcode with Push and Exch.
            31 if p1 != 0 && p2 == 0 => &[p0],
            32 | 33 if p0 >= 0 => &[p0],
            37 if p0 >= 0 && self.build.loads_image => &[p0],
            17 | 57 | 65 | 69 => &[p1],
            41 if p2 != 0 && p1 >= 0 => &[p1],
            58 if p1 >= 0 => &[p1],
            // The section and installation type functions that read a field.
            SECTION_SET if p2 >= 0 => &[p1],
            64 if p2 == 0 => &[p1],
            42 | 43 | 61 => &[p0, p1],
            _ => &[],
        };
        let past =
            |&target: &i32| usize::try_from(target).is_ok_and(|target| target > self.entry_count);
        self.indirect += usize::from(targets.iter().any(|&target| target < 0));
        self.hidden |= targets.iter().any(past)
            // A text can name 16384.
            || variables.iter().any(|variable| !(0..1 << 14).contains(variable))
            || match opcode {
                // SetFlag and IfFlag, of the 14 flags the installer has.
                13 => !(0..14).contains(&p0),
                14 => !(0..14).contains(&p2),
                // SetCtlColors, where the installer writes to the colors.
                36 => !colors.is_multiple_of(COLORS_SIZE) || colors / COLORS_SIZE >= self.colors,
                // The section functions that set a field. The address of the code isn't one of them.
                SECTION_SET => p2 < 0 && !matches!(p2, -1 | -2 | -3 | -6),
                _ => false,
            };
    }

    /// Counts text lookups, decodes and characters against MAX_WORK.
    fn charge(&mut self, characters: usize) -> Result<(), OutOfWork> {
        self.work += characters as u64;
        if self.work > MAX_WORK {
            Err(OutOfWork)
        } else {
            Ok(())
        }
    }

    /// The text of a parameter, with variables spelled out and language strings resolved as the installer does
    /// (GetNSISString in util.c), in the language it runs in. When the languages give different texts each one is listed
    /// with its LANGIDs.
    pub fn resolve(&mut self, field: Field) -> Result<Rc<Parameter>, OutOfWork> {
        let (offset, is_name) = match field {
            Field::Text(offset) => (offset, false),
            Field::EnvironmentName(offset) => (offset, true),
            Field::Fixed(text) => {
                let text = Text::from(&*text);
                return Ok(Rc::new(Parameter { text, known: 0 }));
            }
        };
        self.charge(1)?;
        self.hidden |= usize::try_from(offset).is_ok_and(|offset| offset >= self.units);
        if let Some(found) = self.resolved.get(&(offset, is_name)) {
            return Ok(found.clone());
        }
        let first = self.expand(offset, is_name, None)?;
        // Every compiler writes a language table, so a language string without one refers to a text outside the blocks.
        self.hidden |= first.used_language && self.language_count == 0;
        let found = Rc::new(if first.used_language && self.language_count > 0 {
            self.in_each_language(offset, is_name)?
        } else {
            first.result
        });
        let length = found.text.len();
        if length > 0
            && self.resolved.len() < MAX_CACHE_ENTRIES
            && self.cached + length <= MAX_CACHED
        {
            self.cached += length;
            self.resolved.insert((offset, is_name), found.clone());
        }
        Ok(found)
    }

    /// The one text that every language gives, or each one after its languages, as `[1033] a | [1046,2070] b`.
    fn in_each_language(&mut self, offset: i32, is_name: bool) -> Result<Parameter, OutOfWork> {
        // A header can declare thousands of languages, so this keeps each text once, and its place among them with each
        // language that gives it.
        let mut texts: HashMap<Text, u32> = HashMap::new();
        let mut languages = Vec::new();
        let (mut last, mut place, mut known) = (Text::default(), 0, 0);
        for language in 0..self.language_count {
            let table = self.languages + language * self.language_size;
            let id = u16_at(&self.header, table).unwrap_or(0);
            let found = self.expand(offset, is_name, Some(language))?.result;
            known = known.max(found.known);
            // Most languages give the text of the one before.
            if languages.is_empty() || found.text != last {
                let next = texts.len() as u32;
                place = *texts.entry(found.text.clone()).or_insert(next);
                last = found.text;
            }
            languages.push((place, id));
        }
        if texts.len() > 1 {
            languages.sort_by_key(|&(place, _)| place);
        }
        let mut texts: Vec<(Text, u32)> = texts.into_iter().collect();
        texts.sort_unstable_by_key(|&(_, place)| place);
        let mut all = Text::default();
        let groups = languages.chunk_by(|(one, _), (other, _)| one == other);
        for ((text, index), group) in texts.iter().zip(groups) {
            if texts.len() > 1 {
                all.push_str(if *index == 0 { "[" } else { " | [" });
                for (index, (_, id)) in group.iter().enumerate() {
                    all.push_str(if index == 0 { "" } else { "," });
                    all.push_str(&id.to_string());
                }
                all.push_str("] ");
            }
            all.append(text);
        }
        Ok(Parameter { text: all, known })
    }

    /// The text at an offset in one language, or with language strings left as $LANG(n).
    fn expand(
        &mut self,
        offset: i32,
        is_name: bool,
        language: Option<usize>,
    ) -> Result<Expansion, OutOfWork> {
        let mut out = Expansion {
            language,
            ..Expansion::default()
        };
        self.decode(offset, &mut out)?;
        if out.is_full() {
            self.cut = true;
            let mark = format!("[language strings cut at {MAX_EXPANDED} characters]");
            self.charge(mark.len())?;
            out.result.text.push_str(&mark);
        }
        if is_name {
            out.result.text.strip_percent_signs();
        }
        Ok(out)
    }

    /// Decodes the string at a character offset in the table. A language string that refers back to one it is part of, or
    /// nests too deep, stays $LANG(n), and what language strings add stops at MAX_EXPANDED, which also bounds strings
    /// that repeat others. The text at the offset itself, outside them, is never cut.
    fn decode(&mut self, offset: i32, out: &mut Expansion) -> Result<(), OutOfWork> {
        self.charge(1)?;
        let Ok(mut at) = usize::try_from(offset) else {
            // A parameter that is only a language string holds its index as -index - 1 (lang.cpp).
            return self.language_string(!offset as usize, out);
        };
        let inside = !out.nested.is_empty();
        // The last character, when it is a high surrogate.
        let mut high = None;
        while at < self.units && !(inside && out.is_full()) {
            let unit = self.unit(at);
            at += 1;
            if unit == 0 {
                break;
            }
            // A text that the table cuts goes on in the next block.
            self.hidden |= at >= self.units;
            if unit > SKIP_CODE || at >= self.units {
                // A high surrogate right before a low one makes one character. Any other surrogate stays alone.
                if let Some(high) = high.take()
                    && (0xdc00..0xe000).contains(&unit)
                {
                    out.result.text.complete_pair(high, unit);
                } else {
                    out.result.text.push(unit.into());
                    high = (0xd800..0xdc00).contains(&unit).then_some(unit);
                    out.added += usize::from(inside);
                }
                out.result.known += 1;
                self.charge(1)?;
                continue;
            }
            high = None;
            let value = self.unit(at);
            at += 1;
            // The value is split in two runs of 7 bits, which keeps zero bytes out of the table.
            let number = usize::from(value & 0x7f | value >> 1 & 0x3f80);
            let text = &mut out.result.text;
            let before = text.len();
            match unit {
                LANG_CODE => {
                    // The nested text counts its own characters. The expansion costs one more, so strings that expand to
                    // nothing can't nest and repeat without a bound.
                    self.language_string(number, out)?;
                    out.added += 1;
                    continue;
                }
                SHELL_CODE => text.push_str(&format!("$SHELL({value:#x})")),
                VAR_CODE => match number {
                    0..10 => text.push_str(&format!("${number}")),
                    10..20 => text.push_str(&format!("$R{}", number - 10)),
                    _ => match VARIABLES.get(number - 20) {
                        Some(name) => text.push_str(name),
                        None => text.push_str(&format!("$var{number}")),
                    },
                },
                _ => {
                    text.push(value.into());
                    out.result.known += 1;
                }
            }
            let added = out.result.text.len() - before;
            self.charge(added)?;
            if inside {
                out.added += added;
            }
        }
        Ok(())
    }

    /// Adds the text of a language string, or $LANG(index) without a language, when the table has no valid offset for it
    /// or when it would nest in itself.
    fn language_string(&mut self, index: usize, out: &mut Expansion) -> Result<(), OutOfWork> {
        out.used_language = true;
        let offset = out
            .language
            .filter(|_| index < (self.language_size - LANGTABLE_TOP) / 4)
            .and_then(|language| {
                let table = self.languages + language * self.language_size;
                i32_at(&self.header, table + LANGTABLE_TOP + 4 * index)
            })
            .filter(|&offset| {
                usize::try_from(offset).is_ok_and(|offset| offset * 2 < self.strings_size)
            });
        self.hidden |= out.language.is_some() && offset.is_none();
        // The installer repeats one that holds itself until its buffer is full, and then uses that text.
        let stops = out.nested.contains(&index) || out.nested.len() >= MAX_NESTING;
        self.cut |= offset.is_some() && stops;
        if let Some(offset) = offset
            && !stops
            && !out.is_full()
        {
            out.nested.push(index);
            self.decode(offset, out)?;
            out.nested.pop();
            return Ok(());
        }
        // A placeholder is work too, and a text decoded above charges its own characters.
        let placeholder = format!("$LANG({index})");
        self.charge(placeholder.len())?;
        out.result.text.push_str(&placeholder);
        Ok(())
    }

    fn unit(&self, at: usize) -> u16 {
        u16_at(&self.header, self.strings + 2 * at).unwrap_or(0)
    }

    /// The next text of the string table from an offset on, with its own, or none past the last.
    pub fn next_string(&mut self, from: &mut usize) -> Result<Option<(usize, Text)>, OutOfWork> {
        while *from < self.units {
            let start = *from;
            let mut out = Expansion::default();
            self.decode(start as i32, &mut out)?;
            let end = (start..self.units).find(|&at| self.unit(at) == 0);
            *from = end.unwrap_or(self.units) + 1;
            if !out.result.text.is_empty() {
                return Ok(Some((start, out.result.text)));
            }
        }
        Ok(None)
    }
}

/// Whether a callback, a page or a section can start past the instructions that the header counts, or code can run past
/// the last one.
///
/// The installer doesn't check that count (exec.c). makensis writes the blocks one after the other, so anything between
/// them is refused too. None stands for a field that isn't there.
fn unlisted_code(header: &[u8]) -> Option<bool> {
    let place = |index| block(header, index).map(|(at, count)| (at as usize, count as usize));
    let (pages, sections, entries, strings) = (
        place(PAGES)?,
        place(SECTIONS)?,
        place(ENTRIES)?,
        place(STRINGS)?.0,
    );
    let runs = Cell::new(false);
    let past = |start: i32| {
        usize::try_from(start).is_ok_and(|start| {
            runs.set(true);
            start >= entries.1
        })
    };
    if pages.0 != COMMON_HEADER
        || pages.1.checked_mul(PAGE_SIZE)?.checked_add(pages.0)? != sections.0
        || entries.1.checked_mul(ENTRY_SIZE)?.checked_add(entries.0)? != strings
    {
        return Some(true);
    }
    let room = header.get(sections.0..entries.0)?;
    if !room.len().is_multiple_of(sections.1.max(1)) {
        return Some(true);
    }
    for index in 0..10 {
        if past(i32_at(header, CALLBACKS_AT + 4 * index)?) {
            return Some(true);
        }
    }
    for page in header.get(pages.0..sections.0)?.as_chunks::<PAGE_SIZE>().0 {
        if u32_at(page, PAGE_KIND)? >= PAGE_KINDS {
            return Some(true);
        }
        for index in 0..3 {
            if past(i32_at(page, PAGE_CODE + 4 * index)?) {
                return Some(true);
            }
        }
    }
    if let Some(size) = room.len().checked_div(sections.1) {
        if size <= SECTION_NAME {
            return Some(true);
        }
        for section in room.chunks_exact(size) {
            // The name is short and filled with zeros, so anything else in it can be a section of a smaller size.
            let name = section.get(SECTION_NAME..)?;
            let end = name
                .chunks(2)
                .position(|unit| unit == [0, 0])
                .map_or(name.len(), |units| 2 * units);
            if past(i32_at(section, SECTION_CODE)?)
                || end >= 2 * SHORTEST_LIMIT
                || name.get(end..)?.iter().any(|&byte| byte != 0)
            {
                return Some(true);
            }
        }
    }
    // Code that doesn't end in Return goes on into whatever follows the instructions and then the header.
    Some(runs.get() && u32_at(header, strings - ENTRY_SIZE)? != RETURN)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A script with no instructions and these characters as its string table.
    fn script(units: impl IntoIterator<Item = u16>) -> Script {
        let mut header = vec![0; COMMON_HEADER];
        let strings = units.into_iter().flat_map(u16::to_le_bytes);
        header.extend([0, 0].into_iter().chain(strings));
        let end = header.len();
        for (index, at) in [COMMON_HEADER; 4].into_iter().chain([end]).enumerate() {
            header[4 + 8 * index..8 + 8 * index].copy_from_slice(&(at as u32).to_le_bytes());
        }
        header[CALLBACKS_AT..CALLBACKS_AT + 40].fill(0xff);
        Script::new(header, Build::default()).unwrap()
    }

    #[test]
    fn a_page_or_a_section_that_no_compiler_writes_is_seen() {
        let hidden = |kind: u8, name: usize| {
            let size = SECTION_NAME + 2 * SHORTEST_LIMIT + 2;
            let (sections, entries) = (COMMON_HEADER + PAGE_SIZE, COMMON_HEADER + PAGE_SIZE + size);
            let blocks = [
                (COMMON_HEADER, 1),
                (sections, 1),
                (entries, 0),
                (entries, 0),
                (entries + 2, 0),
            ];
            let mut header = vec![0; entries + 2];
            for (field, (at, count)) in header[4..].chunks_mut(8).zip(blocks) {
                field[..4].copy_from_slice(&(at as u32).to_le_bytes());
                field[4] = count;
            }
            // Nothing has code.
            header[CALLBACKS_AT..CALLBACKS_AT + 40].fill(0xff);
            header[COMMON_HEADER + PAGE_CODE..][..12].fill(0xff);
            header[sections + SECTION_CODE..][..4].fill(0xff);
            header[COMMON_HEADER + PAGE_KIND] = kind;
            header[sections + SECTION_NAME..][..2 * name].fill(97);
            Script::new(header, Build::default()).unwrap().hidden
        };
        assert!(!hidden(6, 1023));
        assert!(hidden(7, 1023));
        assert!(hidden(6, 1024));
    }

    #[test]
    fn an_instruction_that_writes_outside_of_the_variables_is_seen() {
        let hidden = |[opcode, parameters @ ..]: [i32; 7]| {
            let mut script = script([97, 0]);
            script.build.loads_image = true;
            script.check(&Entry {
                opcode: opcode.into(),
                parameters,
            });
            script.hidden
        };
        const LAST: i32 = (1 << 14) - 1;
        for (opcode, field) in [
            (15, 1),
            (17, 2),
            (18, 1),
            (19, 1),
            (24, 1),
            (25, 1),
            (27, 1),
            (29, 1),
            (30, 1),
            (35, 1),
            (38, 1),
            (42, 1),
            (42, 2),
            (43, 1),
            (43, 2),
            (49, 1),
            (52, 1),
            (53, 1),
            (55, 1),
            (57, 2),
            (60, 1),
            (61, 1),
            (61, 2),
            (63, 2),
            (64, 2),
            (65, 2),
            (69, 2),
        ] {
            let mut entry = [opcode, 0, 0, 0, 0, 0, 0];
            for (value, expected) in [(0, false), (LAST, false), (LAST + 1, true), (-1, true)] {
                entry[field] = value;
                assert_eq!(hidden(entry), expected, "{entry:?}");
            }
        }
        // Push takes a text there, and Exch a place in the stack.
        assert!(hidden([31, LAST + 1, 1, 0, 0, 0, 0]));
        assert!(!hidden([31, LAST + 1, 0, 0, 0, 0, 0]) && !hidden([31, LAST + 1, 0, 1, 0, 0, 0]));
        // FindWindow, SendMessage, LoadAndSetImage, ExecWait and FileSeek can give their result to none. Exec has no result.
        for entry in [
            [32, 0, 0, 0, 0, 0, 0],
            [33, 0, 0, 0, 0, 0, 0],
            [37, 0, 0, 0, 0, 0, 0],
            [41, 0, 0, 1, 0, 0, 0],
            [58, 0, 0, 0, 0, 0, 0],
        ] {
            let field = if entry[0] < 40 { 1 } else { 2 };
            for (value, expected) in [(LAST, false), (LAST + 1, true), (-1, false)] {
                let mut entry = entry;
                entry[field] = value;
                assert_eq!(hidden(entry), expected, "{entry:?}");
            }
        }
        assert!(!hidden([41, 0, LAST + 1, 0, 0, 0, 0]));
        // What sets a field of a section or a type has a text or a number there.
        assert!(!hidden([63, 0, LAST + 1, -2, 0, 0, 0]) && !hidden([64, 0, LAST + 1, 1, 0, 0, 0]));
        for (flag, expected) in [(0, false), (13, false), (14, true), (-1, true)] {
            assert_eq!(hidden([13, flag, 0, 0, 0, 0, 0]), expected);
            assert_eq!(hidden([14, 0, 0, flag, 0, 0, 0]), expected);
        }
    }

    #[test]
    fn language_strings_nest_only_so_deep() {
        // Each of 20 language strings holds the next one, and the last one is a letter.
        let mut script = script(
            (1..=20)
                .flat_map(|index| [LANG_CODE, 0x8080 | index, 0])
                .chain([97, 0]),
        );
        script.languages = script.header.len();
        script.language_size = LANGTABLE_TOP + 4 * 21;
        script.language_count = 1;
        script.header.extend([0; LANGTABLE_TOP]);
        script
            .header
            .extend((0..21).flat_map(|index| i32::to_le_bytes(1 + 3 * index)));
        let mut text = |offset| {
            let text = script.resolve(Field::Text(offset)).unwrap();
            (text.text.shown().to_owned(), script.cut)
        };
        assert_eq!(text(1 + 3 * 4), ("a".into(), false));
        assert_eq!(text(1 + 3 * 3), ("$LANG(20)".into(), true));
        assert_eq!(text(1), ("$LANG(17)".into(), true));
    }

    #[test]
    fn a_language_string_that_holds_itself_is_not_whole() {
        // The first one is a letter and the second one, the second one holds the first, and the third one is a letter.
        let mut script = script([97, LANG_CODE, 0x8081, 0, LANG_CODE, 0x8080, 0, 98, 0]);
        script.languages = script.header.len();
        script.language_size = LANGTABLE_TOP + 4 * 3;
        script.language_count = 1;
        script.header.extend([0; LANGTABLE_TOP]);
        script
            .header
            .extend([1, 5, 8].into_iter().flat_map(i32::to_le_bytes));
        for (index, expected, cut) in [
            (2, "b", false),
            (0, "a$LANG(0)", true),
            (1, "a$LANG(1)", true),
        ] {
            script.cut = false;
            let text = script.resolve(Field::Text(-index - 1)).unwrap();
            assert_eq!((text.text.shown(), script.cut), (expected, cut));
        }
    }

    #[test]
    fn the_cache_holds_only_so_many_texts() {
        let count = MAX_CACHE_ENTRIES as i32 + 100;
        let mut script = script([97, 0].repeat(count as usize));
        for index in 0..count {
            let found = script.resolve(Field::Text(1 + 2 * index)).unwrap();
            assert_eq!(found.text.len(), 1);
        }
        assert_eq!(script.resolved.len(), MAX_CACHE_ENTRIES);
        assert_eq!(script.cached, MAX_CACHE_ENTRIES);
    }

    #[test]
    fn the_cache_holds_only_so_many_characters() {
        let mut script = script(vec![97; MAX_CACHED / 2 + 10]);
        script.resolve(Field::Text(1)).unwrap();
        script.resolve(Field::Text(2)).unwrap();
        assert_eq!(script.resolved.len(), 1);
        assert!(script.cached <= MAX_CACHED);
    }

    #[test]
    fn every_lookup_is_work() {
        let mut script = script([97, 97, 0]);
        let mut cost = |offset| {
            let before = script.work;
            script.resolve(Field::Text(offset)).unwrap();
            (script.work - before, script.resolved.len())
        };
        // The lookup, the decode and two characters, then only the lookup.
        assert_eq!([cost(1), cost(1)], [(4, 1), (1, 1)]);
        // An empty text and an offset past the table, which are never kept.
        assert_eq!([cost(0), cost(0), cost(999), cost(999)], [(2, 1); 4]);
        // A lookup that takes the work to its limit goes on, and the next one doesn't.
        script.work = MAX_WORK - 1;
        assert!(script.resolve(Field::Text(1)).is_ok());
        assert!(script.resolve(Field::Text(1)).is_err());
    }
}
