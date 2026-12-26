//! Validated sections and metadata of a decoded script (AX).

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Arguments;

use memchr::{memchr, memrchr};

use crate::bytes::{i16_at, i32_at, u16_at, u32_at};
use crate::scramble::{HEADER_SIZE, SCRIPT_ID};
use crate::text::{Encoding, choose_encoding};

type Result<T, E = String> = std::result::Result<T, E>;
/// Start and end of a part of the script.
type Span = (usize, usize);

const PLUGIN_HEADER_SIZE: usize = 96;
const EXTENDED_HEADER_SIZE: usize = 112;
/// Name of each section, offset of its fields in the header and width of its records.
const SECTIONS: [(&str, usize, usize); 11] = [
    ("CS", 16, 2),
    ("DS", 24, 1),
    ("OT", 32, 4),
    ("DI", 40, 1),
    ("LIBDAT", 48, 16),
    ("FINFO", 56, 28),
    ("MINFO", 64, 8),
    ("FINFO2", 72, 1),
    ("HPIDAT", 80, 16),
    ("SR", 96, 1),
    ("EXOPT", 104, 4),
];
pub const IID_SIZE: usize = 16;
const UTF8_RUNTIMES: [&[u8]; 3] = [b"hsp3utf", b"hsp3utf.exe", b"hsp3utf.hrt"];
const BOOTOPT_RUNTIME: u32 = 0x1000;
const BOOTOPT_UTF8: u32 = 0x20000;

const LIBDAT_NONE: i32 = 0;
pub const LIBDAT_DLL: i32 = 1;
const LIBDAT_MODULE: i32 = 3;
pub const LIBDAT_COM: i32 = 4;
const COM_OBJECT_PARAM: i16 = -12;
/// The name that a record leaves out.
const NO_NAME: i32 = -1;

/// What strings can add up to beyond the size of DS. The compiler doesn't make them overlap, and a
/// file made for it can start one at each byte of another.
const OVERLAP_LIMIT: usize = 256 << 20;
pub const OVERLAPS: &str = "overlaps other strings that add up to far more than DS";

pub struct Library {
    pub flag: i32,
    pub name: i32,
    pub clsid: i32,
}

pub struct Function {
    /// Index of a library, or the kind of a function that the script defines itself.
    pub library: i16,
    subid: i16,
    param_start: i32,
    param_count: i32,
    pub name: i32,
    stack_size: i32,
    pub target: i32,
}

impl Function {
    pub fn is_dll(&self) -> bool {
        matches!(self.subid, -3 | -5)
    }

    pub fn is_com(&self) -> bool {
        self.subid == -7
    }

    /// What the function is when the script defines it itself.
    pub fn role(&self) -> Option<&'static str> {
        match self.library {
            -1 => Some("command"),
            -2 => Some("function"),
            -3 => Some("structure"),
            _ => None,
        }
    }
}

pub struct Parameter {
    pub kind: i16,
    pub subid: i16,
    pub offset: i32,
}

/// The flag of a plug-in that the runtime loads before the first instruction.
pub const PLUGIN_LOADED: i16 = 0;

pub struct Plugin {
    pub flag: i16,
    pub library: i32,
    pub function: i32,
}

pub struct Script<'a> {
    pub version: u32,
    pub variables: i32,
    /// CS, the bytecode.
    pub code: &'a [u8],
    /// DS, the strings and the other constants.
    pub data: &'a [u8],
    /// OT, the target of each label.
    pub labels: &'a [u8],
    pub libraries: Vec<Library>,
    pub functions: Vec<Function>,
    pub parameters: Vec<Parameter>,
    pub plugins: Vec<Plugin>,
    pub iids: Vec<usize>,
    /// Start and end in DS of each name that the records point to.
    pub metadata: BTreeMap<usize, usize>,
    pub utf8_hint: bool,
    pub metadata_encoding: Encoding,
    pub metadata_warning: Option<String>,
    /// The part of DS up to its last NUL. No string ends after it.
    terminated: usize,
    /// What the strings that are still to be read can add up to.
    left: Cell<usize>,
}

impl<'a> Script<'a> {
    /// Checks everything that the reports use, so that they can't fail halfway.
    pub fn read(file: &'a [u8], metadata_encoding: Option<Encoding>) -> Result<Self> {
        if file.len() < HEADER_SIZE || !file.starts_with(&SCRIPT_ID) {
            return Err("invalid AX header".to_owned());
        }
        let (header, sections) = read_sections(file)?;
        let [code_start, ..] = sections.map(|(start, _)| start);
        let [
            code,
            data,
            labels,
            _,
            libraries,
            functions,
            parameters,
            _,
            plugins,
            _,
            options,
        ] = sections.map(|(start, end)| file.get(start..end).unwrap_or_default());
        let [.., (runtime_start, runtime_end), _] = sections;
        let mut utf8_hint = false;
        if header > HEADER_SIZE {
            let boot = u32_at(file, 88);
            utf8_hint = boot & BOOTOPT_UTF8 != 0;
            if boot & BOOTOPT_RUNTIME != 0 {
                let within = if header == EXTENDED_HEADER_SIZE {
                    (runtime_start, runtime_end)
                } else {
                    (header, code_start)
                };
                let name = runtime_name(file, within)?.to_ascii_lowercase();
                utf8_hint |= UTF8_RUNTIMES.contains(&name.as_slice());
            }
        }
        let mut script = Script {
            version: u32_at(file, 4),
            variables: i32_at(file, 8),
            code,
            data,
            labels,
            libraries: records::<16, _>(libraries, |r| Library {
                flag: i32_at(r, 0),
                name: i32_at(r, 4),
                clsid: i32_at(r, 12),
            }),
            functions: records::<28, _>(functions, |r| Function {
                library: i16_at(r, 0),
                subid: i16_at(r, 2),
                param_start: i32_at(r, 4),
                param_count: i32_at(r, 8),
                name: i32_at(r, 12),
                stack_size: i32_at(r, 16),
                target: i32_at(r, 20),
            }),
            parameters: records::<8, _>(parameters, |r| Parameter {
                kind: i16_at(r, 0),
                subid: i16_at(r, 2),
                offset: i32_at(r, 4),
            }),
            plugins: records::<16, _>(plugins, |r| Plugin {
                flag: i16_at(r, 0),
                library: i32_at(r, 4),
                function: i32_at(r, 8),
            }),
            iids: Vec::new(),
            metadata: BTreeMap::new(),
            utf8_hint,
            metadata_encoding: Encoding::Cp932,
            metadata_warning: None,
            terminated: memrchr(0, data).map_or(0, |last| last + 1),
            // The names, the literals and the entries of EXOPT are each about as long as DS at
            // most.
            left: Cell::new(3 * data.len() + OVERLAP_LIMIT),
        };
        script.iids = script.read_iids()?;
        script.metadata = script.read_names()?;
        script.check_options(options)?;
        let names = script.metadata.iter();
        let names = names.map(|(&start, &end)| script.bytes((start, end)));
        // PutDSBuf does not request the runtime string conversion used by PutDS.
        (script.metadata_encoding, script.metadata_warning) =
            choose_encoding(metadata_encoding, names, false, "AX metadata strings");
        Ok(script)
    }

    pub fn bytes(&self, (start, end): Span) -> &'a [u8] {
        self.data.get(start..end).unwrap_or_default()
    }

    /// The string of DS at `index`, or what is wrong with it.
    pub fn string_at(&self, index: i64) -> Result<Span, &'static str> {
        let start = usize::try_from(index).unwrap_or(usize::MAX);
        if start >= self.data.len() {
            return Err("does not point to a string in DS");
        }
        let rest = self.data.get(start..self.terminated).unwrap_or_default();
        let length = memchr(0, rest).ok_or("points to an unterminated string in DS")?;
        self.left
            .set(self.left.get().checked_sub(length).ok_or(OVERLAPS)?);
        let end = start + length;
        let after = self.iids.partition_point(|iid| *iid <= end);
        let last = after.checked_sub(1).and_then(|last| self.iids.get(last));
        if last.is_some_and(|iid| iid + IID_SIZE > start) {
            return Err("overlaps a binary COM IID in DS");
        }
        Ok((start, end))
    }

    /// Text of a name that the records point to, or `None` for one that they leave out.
    pub fn name(&self, index: i32) -> Option<String> {
        let start = usize::try_from(index).ok()?;
        let end = *self.metadata.get(&start)?;
        Some(self.metadata_encoding.decode(self.bytes((start, end))))
    }

    /// The library of a DLL or COM function.
    pub fn library(&self, function: &Function) -> Option<&Library> {
        self.libraries.get(usize::try_from(function.library).ok()?)
    }

    fn read_iids(&self) -> Result<Vec<usize>> {
        let libraries = self.libraries.iter();
        let positions: BTreeSet<i32> = libraries
            .filter(|library| library.flag == LIBDAT_COM)
            .map(|library| library.name)
            .collect();
        let mut iids = Vec::new();
        let mut free = 0;
        for position in positions {
            let start = usize::try_from(position).unwrap_or(usize::MAX);
            if start.saturating_add(IID_SIZE) > self.data.len() {
                return Err("a COM IID runs past the bounds of the data segment".to_owned());
            }
            if start < free {
                return Err("COM IIDs overlap in the data segment".to_owned());
            }
            free = start + IID_SIZE;
            iids.push(start);
        }
        Ok(iids)
    }

    /// Checks the records and returns the names that they point to.
    fn read_names(&self) -> Result<BTreeMap<usize, usize>> {
        let mut names = BTreeMap::new();
        let mut add = |index: i32, what: Arguments| -> Result<()> {
            let known = usize::try_from(index).is_ok_and(|index| names.contains_key(&index));
            if !known {
                let string = self.string_at(index.into());
                let (start, end) = string.map_err(|problem| format!("{what} {problem}"))?;
                names.insert(start, end);
            }
            Ok(())
        };
        for (index, library) in self.libraries.iter().enumerate() {
            match library.flag {
                LIBDAT_DLL if library.name != NO_NAME => {
                    add(library.name, format_args!("DLL library {index} name"))?;
                }
                LIBDAT_COM if library.clsid != NO_NAME => {
                    let what = format!("COM class reference {index}");
                    add(library.clsid, format_args!("{what}"))?;
                    let start = usize::try_from(library.clsid).unwrap_or_default();
                    if self.data.get(start) == Some(&0) {
                        return Err(format!("{what} points to an empty string in DS"));
                    }
                }
                LIBDAT_NONE | LIBDAT_DLL | LIBDAT_MODULE | LIBDAT_COM => {}
                flag => {
                    return Err(format!(
                        "LIBDAT record {index} has invalid on-disk type {flag}"
                    ));
                }
            }
        }
        let mut declared = BTreeSet::new();
        for (index, function) in self.functions.iter().enumerate() {
            let parameters = self.parameters_of(index, function)?;
            let library = self.library(function);
            if function.is_com() {
                if library.is_none_or(|library| library.flag != LIBDAT_COM) {
                    return Err("a COM function refers to an invalid interface".to_owned());
                }
                if is_com_declaration(index, function, parameters)?
                    && !declared.insert(function.library)
                {
                    return Err(format!(
                        "COM interface {} has multiple declarations",
                        function.library
                    ));
                }
            } else if function.library >= 0 || matches!(function.subid, -6..=-3) {
                // The runtime changes the subid to -4 or -6 after it binds a function.
                if !function.is_dll() {
                    return Err(format!(
                        "DLL function {index} has invalid on-disk type {}",
                        function.subid
                    ));
                }
                if library.is_none_or(|library| library.flag != LIBDAT_DLL) {
                    return Err(format!("DLL function {index} refers to an invalid library"));
                }
                if function.name != NO_NAME {
                    add(function.name, format_args!("DLL function {index} name"))?;
                }
            } else if function.role().is_some() {
                add(function.name, format_args!("module function {index} name"))?;
            } else {
                return Err(format!(
                    "FINFO record {index} has invalid type or library index {}",
                    function.library
                ));
            }
        }
        for (index, library) in self.libraries.iter().enumerate() {
            let is_declared = i16::try_from(index).is_ok_and(|index| declared.contains(&index));
            if library.flag == LIBDAT_COM && !is_declared {
                return Err(format!("COM interface {index} has no declaration"));
            }
        }
        for (index, plugin) in self.plugins.iter().enumerate() {
            let what = format!("HPIDAT record {index}");
            add(plugin.library, format_args!("{what} library name"))?;
            add(plugin.function, format_args!("{what} function name"))?;
        }
        Ok(names)
    }

    fn parameters_of(&self, index: usize, function: &Function) -> Result<&[Parameter]> {
        let fields = [
            function.param_start,
            function.param_count,
            function.stack_size,
        ];
        let [Ok(start), Ok(count), Ok(_)] = fields.map(usize::try_from) else {
            return Err(format!(
                "FINFO record {index} has a negative parameter range or stack size"
            ));
        };
        self.parameters
            .get(start..start + count)
            .ok_or_else(|| format!("FINFO record {index} has a parameter range outside MINFO"))
    }

    fn check_options(&self, options: &[u8]) -> Result<()> {
        let mut pos = 0;
        let mut strings = Vec::new();
        while pos < options.len() {
            let (tag, length) = (u16_at(options, pos), usize::from(u16_at(options, pos + 2)));
            pos += 4;
            // The compiler counts DSINDEX entries but writes the VARFIX length in bytes.
            let size = match (tag, length) {
                (0, 0) if pos == options.len() => return self.check_strings(strings),
                (0, _) => return Err("AX EXOPT has an invalid terminator".to_owned()),
                (1, 1..) => length * 4,
                (2, 8) => length,
                _ => {
                    return Err(format!(
                        "AX EXOPT has an unsupported tag or invalid length for tag {tag}"
                    ));
                }
            };
            let Some(record) = options.get(pos..pos + size) else {
                return Err(format!("AX EXOPT record {tag} is truncated"));
            };
            if tag == 1 {
                strings.extend(
                    record
                        .as_chunks::<4>()
                        .0
                        .iter()
                        .map(|entry| i32_at(entry, 0)),
                );
            } else {
                let (variable, kind) = (i32_at(record, 0), i32_at(record, 4));
                if !(0..self.variables).contains(&variable) || !(1..=5).contains(&kind) {
                    return Err("AX EXOPT VARFIX has an invalid variable index or type".to_owned());
                }
            }
            pos += size;
        }
        if pos > 0 {
            return Err("AX EXOPT is missing its terminator".to_owned());
        }
        Ok(())
    }

    /// Checks the strings that EXOPT points to. In order, one that is inside another needs no other
    /// search for its end.
    fn check_strings(&self, mut strings: Vec<i32>) -> Result<()> {
        strings.sort_unstable();
        let mut checked = None;
        for start in strings {
            if checked.is_none_or(|end| start as usize > end) {
                let string = self.string_at(start.into());
                let (_, end) =
                    string.map_err(|problem| format!("EXOPT DSINDEX entry {problem}"))?;
                checked = Some(end);
            }
        }
        Ok(())
    }

    /// The functions of each library, by its index.
    pub fn functions_by_library(&self) -> Vec<Vec<&Function>> {
        let mut found: Vec<_> = self.libraries.iter().map(|_| Vec::new()).collect();
        for function in &self.functions {
            let library = usize::try_from(function.library).ok();
            if let Some(functions) = library.and_then(|library| found.get_mut(library)) {
                functions.push(function);
            }
        }
        found
    }

    /// IID of an interface, and the name of its class with its kind, a CLSID or a ProgID.
    pub fn com_interface(&self, library: &Library) -> (String, Option<(&'static str, String)>) {
        let start = usize::try_from(library.name).unwrap_or_default();
        let iid = self.bytes((start, start + IID_SIZE));
        let [clock, node] = [8, 10].map(|at| u16_at(iid, at).swap_bytes());
        let iid = format!(
            "{:08X}-{:04X}-{:04X}-{clock:04X}-{node:04X}{:08X}",
            u32_at(iid, 0),
            u16_at(iid, 4),
            u16_at(iid, 6),
            u32_at(iid, 12).swap_bytes()
        );
        let class = self.name(library.clsid);
        (iid, class.map(|class| (class_kind(&class), class)))
    }
}

fn records<const N: usize, T>(section: &[u8], read: impl Fn(&[u8; N]) -> T) -> Vec<T> {
    section.as_chunks().0.iter().map(read).collect()
}

/// Tells the record that declares an interface from the ones of its methods.
fn is_com_declaration(index: usize, function: &Function, parameters: &[Parameter]) -> Result<bool> {
    if function.name != NO_NAME {
        return Err(format!("COM record {index} must omit its function name"));
    }
    if function.target == -1 && parameters.is_empty() && function.stack_size == 0 {
        return Ok(true);
    }
    if function.target < 0 {
        return Err(format!("COM record {index} has an invalid vtable slot"));
    }
    let takes_object = parameters
        .first()
        .is_some_and(|first| first.kind == COM_OBJECT_PARAM && first.offset == 0);
    if !takes_object || function.stack_size < 4 {
        return Err(format!(
            "COM method {index} has no first COM object parameter"
        ));
    }
    Ok(false)
}

/// The size of the header and the place of each section, empty for one that this header doesn't
/// have.
fn read_sections(file: &[u8]) -> Result<(usize, [Span; SECTIONS.len()])> {
    let (version, declared) = (u32_at(file, 4), u32_at(file, 12));
    if declared as usize != file.len() {
        return Err(format!(
            "AX declares {declared} bytes but contains {}",
            file.len()
        ));
    }
    let code_start = u32_at(file, 16) as usize;
    // Older headers can end before HPIDAT, or carry the runtime name just after it.
    let header = match version {
        0x350.. => EXTENDED_HEADER_SIZE,
        _ if code_start == HEADER_SIZE => HEADER_SIZE,
        _ => PLUGIN_HEADER_SIZE,
    };
    if !(header..=file.len()).contains(&code_start) {
        return Err("AX code section starts outside the payload".to_owned());
    }
    let mut sections = [(0, 0); SECTIONS.len()];
    for ((name, field, width), section) in SECTIONS.into_iter().zip(&mut sections) {
        if field + 8 > header || name == "EXOPT" && version < 0x360 {
            continue;
        }
        let start = u32_at(file, field) as usize;
        let size = match name {
            "HPIDAT" => usize::try_from(i16_at(file, field + 4)).ok(),
            _ => Some(u32_at(file, field + 4) as usize),
        };
        let Some(size) = size.filter(|size| size.is_multiple_of(width)) else {
            return Err(format!("AX {name} section has an incomplete record"));
        };
        if start + size > file.len() {
            return Err(format!("AX {name} section runs past the end of the script"));
        }
        if size > 0 && start < header {
            return Err(format!("AX {name} section overlaps the header"));
        }
        *section = (start, start + size);
    }
    let names = SECTIONS.map(|(name, ..)| name);
    let mut occupied: Vec<_> = sections.into_iter().zip(names).collect();
    occupied.retain(|((start, end), _)| start != end);
    occupied.sort_unstable();
    let mut free = header;
    for ((start, end), name) in occupied {
        if start < free {
            return Err(format!("AX {name} section overlaps another section"));
        }
        free = end;
    }
    let [.., (_, runtime_end), _] = sections;
    if runtime_end > code_start {
        return Err("AX runtime options extend beyond the code start".to_owned());
    }
    Ok((header, sections))
}

fn runtime_name(file: &[u8], (start, end): Span) -> Result<&[u8]> {
    let offset = u32_at(file, 92) as usize;
    let rest = file.get(offset..end).unwrap_or_default();
    if offset < start || rest.is_empty() {
        return Err("AX runtime name is outside the runtime options".to_owned());
    }
    match rest.split(|byte| *byte == 0).next() {
        Some(name) if !name.is_empty() && name.len() < rest.len() => Ok(name),
        _ => Err("AX runtime name is empty or unterminated".to_owned()),
    }
}

/// Whether the class of an interface is a CLSID or a ProgID.
fn class_kind(name: &str) -> &'static str {
    let is_guid = name.len() == 38
        && name.bytes().enumerate().all(|(index, byte)| match index {
            0 => byte == b'{',
            37 => byte == b'}',
            9 | 14 | 19 | 24 => byte == b'-',
            _ => byte.is_ascii_hexdigit(),
        });
    if is_guid { "CLSID" } else { "ProgID" }
}

#[cfg(test)]
pub mod tests {
    use super::*;

    /// What reading a script of HSP 3.6 says, with these sections by the offset of their fields.
    fn problem(boot: u32, sections: &[(usize, &[u8])]) -> Option<String> {
        let file = script(boot, sections);
        Script::read(&file, None).err()
    }

    pub fn script(boot: u32, sections: &[(usize, &[u8])]) -> Vec<u8> {
        let mut file = vec![0; EXTENDED_HEADER_SIZE];
        let put = |file: &mut Vec<u8>, at: usize, value: usize| {
            file[at..at + 4].copy_from_slice(&(value as u32).to_le_bytes());
        };
        file[..4].copy_from_slice(&SCRIPT_ID);
        put(&mut file, 4, 0x360);
        put(&mut file, 8, 1);
        put(&mut file, 16, EXTENDED_HEADER_SIZE);
        put(&mut file, 88, boot as usize);
        put(&mut file, 92, EXTENDED_HEADER_SIZE);
        for (field, content) in sections {
            let start = file.len();
            put(&mut file, *field, start);
            put(&mut file, field + 4, content.len());
            file.extend(*content);
            if *field == 96 {
                // The runtime options come before the code.
                let end = file.len();
                put(&mut file, 16, end);
            }
        }
        let size = file.len();
        put(&mut file, 12, size);
        file
    }

    pub fn words(words: &[i32]) -> Vec<u8> {
        words.iter().flat_map(|word| word.to_le_bytes()).collect()
    }

    #[test]
    fn the_name_of_the_runtime_hints_at_utf8_in_any_case() {
        for (name, hint) in [
            ("HSP3UTF.exe\0", true),
            ("hsp3utf\0", true),
            ("hsp3\0", false),
        ] {
            let file = script(BOOTOPT_RUNTIME, &[(96, name.as_bytes())]);
            let read = Script::read(&file, None);
            assert_eq!(read.map(|script| script.utf8_hint), Ok(hint));
        }
        let unterminated = problem(BOOTOPT_RUNTIME, &[(96, b"hsp3")]);
        assert_eq!(
            unterminated.unwrap(),
            "AX runtime name is empty or unterminated"
        );
        let mut file = script(0, &[(24, b""), (96, b"ab")]);
        file[16] -= 1;
        let error = Script::read(&file, None).err();
        assert_eq!(
            error.unwrap(),
            "AX runtime options extend beyond the code start"
        );
    }

    #[test]
    fn com_records_are_checked() {
        let library = |iid| words(&[LIBDAT_COM, iid, 0, NO_NAME]);
        let function = |stack: i32, slot| {
            // Library 0 and the subid of COM, with one parameter for a method.
            let count = i32::from(slot >= 0);
            words(&[-7 << 16, 0, count, NO_NAME, stack, slot, 0])
        };
        let object = [(-12_i16).to_le_bytes(), [0; 2], [0; 2], [0; 2]].concat();
        let read = |libraries: &[i32], stack| {
            let libraries: Vec<_> = libraries.iter().flat_map(|iid| library(*iid)).collect();
            let functions = [function(0, -1), function(stack, 0)].concat();
            problem(
                0,
                &[
                    (24, &[0; 40]),
                    (48, &libraries),
                    (56, &functions),
                    (64, &object),
                ],
            )
        };
        assert_eq!(read(&[4], 4), None);
        assert_eq!(
            read(&[4], 3).unwrap(),
            "COM method 1 has no first COM object parameter"
        );
        assert_eq!(
            read(&[4, 20], 4).unwrap(),
            "COM interface 1 has no declaration"
        );
        assert_eq!(
            read(&[4, 19], 4).unwrap(),
            "COM IIDs overlap in the data segment"
        );
    }

    #[test]
    fn no_string_touches_an_iid() {
        // The IID takes 16 bytes from offset 4, and the text before it ends at offset 3 or runs
        // into it.
        let read_all = |data: &[u8], name, options: &[u8]| {
            let libraries = words(&[LIBDAT_COM, 4, 0, NO_NAME, LIBDAT_DLL, name, 0, 0]);
            let declaration = words(&[-7 << 16, 0, 0, NO_NAME, 0, -1, 0]);
            problem(
                0,
                &[
                    (24, data),
                    (48, &libraries),
                    (56, &declaration),
                    (104, options),
                ],
            )
        };
        let read = |data: &[u8], name| read_all(data, name, &[]);
        let mut data = [0; 24];
        data[..3].copy_from_slice(b"abc");
        assert_eq!(read(&data, 0), None);
        assert_eq!(read(&data, 20), None);
        let message = "DLL library 1 name overlaps a binary COM IID in DS";
        assert_eq!(read(&data, 19).unwrap(), message);
        let error = read_all(&data, 0, &words(&[2 << 16 | 1, 20, 19, 0]));
        let expected = "EXOPT DSINDEX entry overlaps a binary COM IID in DS";
        assert_eq!(error.unwrap(), expected);
        data[3] = b'd';
        assert_eq!(read(&data, 0).unwrap(), message);
    }

    #[test]
    fn fixed_variables_have_an_index_and_a_type() {
        for (variable, kind, is_valid) in [
            (0, 1, true),
            (0, 5, true),
            (0, 0, false),
            (0, 6, false),
            (1, 1, false),
            (-1, 1, false),
        ] {
            let options = words(&[8 << 16 | 2, variable, kind, 0]);
            assert_eq!(problem(0, &[(104, &options)]).is_none(), is_valid);
        }
    }

    #[test]
    fn class_names_are_only_clsids_when_they_have_the_form() {
        let clsid = "{0002DF01-0000-0000-C000-000000000046}";
        assert_eq!(class_kind(clsid), "CLSID");
        let mut others = vec![clsid[..37].to_owned(), format!("{clsid}0")];
        others.extend((0..38).map(|at| format!("{}G{}", &clsid[..at], &clsid[at + 1..])));
        for name in others {
            assert_eq!(class_kind(&name), "ProgID", "{name}");
        }
    }

    #[test]
    fn the_types_that_the_runtime_gives_a_function_are_refused() {
        // Without a library, any other type is of a module function.
        for (kind, is_valid) in [(-7, false), (-6, false), (-4, false), (-2, true)] {
            let function = words(&[kind << 16 | 0xffff, 0, 0, 0, 0, 0, 0]);
            let problem = problem(0, &[(24, b"f\0"), (56, &function)]);
            assert_eq!(problem.is_none(), is_valid, "{kind} {problem:?}");
        }
    }
}
