//! Synthetic packages whose classes are tied by exports and imports, shared
//! by the tests of the images and of the classes and by the accounting tests
//! of the library. Every name is made up.

#![allow(dead_code)]

pub const BASE: u32 = 0x40_0000;
/// From the first cell of a class to the field for its parent.
pub const PARENT: u32 = 4 * PARENT_SLOT as u32;
const PARENT_SLOT: usize = 10;
const TEXT_RVA: u32 = 0x1000;
const HEADERS: usize = 0x1000;
const OPTIONAL: usize = 0x98;
/// Where the headers of the sections start and the size of each, in a PE32.
pub const SECTIONS: usize = OPTIONAL + 96 + 16 * 8;
pub const SECTION: usize = 40;

fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

pub fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// What an entry of the export table leads to.
#[derive(Clone)]
enum Export {
    Address(u32),
    Forward(String),
}

/// A PE32 with one section that has code, classes and tables, as the CODE
/// section of a Delphi package, and a relocation section.
#[derive(Clone)]
pub struct Package {
    /// The name in the export directory. Without it the image has no export
    /// directory.
    pub module: Option<String>,
    /// Names in the pointer table, above those that exist when it is damaged.
    pub missing_names: u32,
    /// An entry of the relocation table that no byte of the image has.
    pub damaged_relocations: bool,
    /// The image has no relocation table.
    pub fixed: bool,
    /// The headers do not say that the image has no relocation table.
    pub unmarked: bool,
    /// Whether the relocations of each page go from the last to the first.
    pub backwards: bool,
    /// Data sections after the others.
    pub more_sections: u32,
    /// The headers of a PE32+.
    pub wide: bool,
    text: Vec<u8>,
    relocations: Vec<u32>,
    /// Entries of other types.
    others: Vec<(u32, u16)>,
    exports: Vec<(Option<String>, Export)>,
    /// The lookup table, the module name and the slots of each descriptor.
    imports: Vec<[u32; 3]>,
}

/// The parts of a class that a test sets, all absent by default.
#[derive(Clone, Copy, Default)]
pub struct Class<'n> {
    pub name: &'n [u8],
    /// The cell that names the parent, 0 for a root.
    pub parent: u32,
    /// The interface table and the published fields.
    pub interfaces: u32,
    pub fields: u32,
    /// The table of published and described methods.
    pub method_table: u32,
    /// The size of an instance.
    pub size: u32,
    /// The layout of Delphi 2009 or later.
    pub modern: bool,
    /// Bytes from an aligned address to the class.
    pub shift: usize,
    /// The name is before the class, so no structure of its own ends its
    /// table, unlike what the compilers write.
    pub endless: bool,
    /// The methods that `TObject` declares, from the last one back.
    pub inherited: &'n [u32],
    pub methods: &'n [u32],
}

/// A method that the extended RTTI of a class describes.
#[derive(Clone, Copy, Default)]
pub struct Method<'n> {
    pub name: &'n str,
    pub code: u32,
    pub flags: u16,
    pub index: i16,
    /// The convention, the cell of the result and the parameters.
    pub signature: Option<(u8, u32, &'n [Param<'n>])>,
}

/// The flags, the cell of the type, the place and the name.
pub type Param<'n> = (u8, u32, u16, &'n str);

/// Where the VMT of a class is and the cell that names the class.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Vmt {
    pub vmt: u32,
    pub cell: u32,
}

impl Package {
    pub fn new(module: &str) -> Self {
        Self {
            module: (!module.is_empty()).then(|| module.to_owned()),
            missing_names: 0,
            damaged_relocations: false,
            fixed: false,
            unmarked: false,
            backwards: false,
            more_sections: 0,
            wide: false,
            text: Vec::new(),
            relocations: Vec::new(),
            others: Vec::new(),
            exports: Vec::new(),
            imports: Vec::new(),
        }
    }

    /// The address of the next byte.
    pub fn here(&self) -> u32 {
        BASE + TEXT_RVA + self.text.len() as u32
    }

    pub fn put(&mut self, bytes: &[u8]) -> u32 {
        let va = self.here();
        self.text.extend_from_slice(bytes);
        va
    }

    pub fn align(&mut self) {
        while !self.text.len().is_multiple_of(4) {
            self.text.push(0);
        }
    }

    pub fn dword(&mut self, value: u32) -> u32 {
        self.put(&value.to_le_bytes())
    }

    /// The address `va` in a dword, relocated unless it is 0.
    pub fn pointer(&mut self, va: u32) -> u32 {
        if va != 0 {
            self.relocations.push(self.here() - BASE);
        }
        self.dword(va)
    }

    /// One more address in the relocation table.
    pub fn relocate(&mut self, at: u32) {
        self.relocations.push(at - BASE);
    }

    /// An entry of the type `kind` for `at` in the relocation table.
    pub fn relocate_as(&mut self, at: u32, kind: u16) {
        self.others.push((at - BASE, kind));
    }

    /// Takes the dword at `at` from the relocation table.
    pub fn leave_unrelocated(&mut self, at: u32) {
        self.relocations.retain(|&rva| rva != at - BASE);
    }

    /// Replaces the dword at `at`.
    pub fn patch(&mut self, at: u32, value: u32) {
        put32(&mut self.text, (at - BASE - TEXT_RVA) as usize, value);
        if value != 0 && !self.relocations.contains(&(at - BASE)) {
            self.relocations.push(at - BASE);
        }
    }

    /// Code that only returns.
    pub fn method(&mut self) -> u32 {
        self.put(&[0xc3])
    }

    pub fn export(&mut self, name: &str, va: u32) {
        self.exports.push((
            Some(name.to_owned()),
            Export::Address(va.wrapping_sub(BASE)),
        ));
    }

    /// An export without a name, or a hole when `va` is 0. The ordinal of the
    /// first export is 1.
    pub fn export_ordinal(&mut self, va: u32) -> u16 {
        let rva = if va == 0 { 0 } else { va - BASE };
        self.exports.push((None, Export::Address(rva)));
        self.exports.len() as u16
    }

    /// `name` taken from another module, as in `other.Symbol`.
    pub fn forward(&mut self, name: &str, target: &str) {
        self.exports
            .push((Some(name.to_owned()), Export::Forward(target.to_owned())));
    }

    fn import_entry(&mut self, module: &str, lookup: u32) -> u32 {
        let name = self.put(module.as_bytes());
        self.put(&[0]);
        self.align();
        let table = self.dword(lookup);
        self.dword(0);
        let slot = self.dword(lookup);
        self.dword(0);
        self.imports.push([table, name, slot]);
        slot
    }

    /// Imports `symbol` and returns its slot.
    pub fn import(&mut self, module: &str, symbol: &str) -> u32 {
        self.align();
        let hint = self.put(&[0, 0]);
        self.put(symbol.as_bytes());
        self.put(&[0]);
        self.import_entry(module, hint - BASE)
    }

    pub fn import_ordinal(&mut self, module: &str, ordinal: u16) -> u32 {
        self.import_entry(module, 0x8000_0000 | u32::from(ordinal))
    }

    /// One more descriptor that fills `slot`.
    pub fn import_again(&mut self, slot: u32) {
        let mut entry = *self.imports.last().unwrap();
        entry[2] = slot;
        self.imports.push(entry);
    }

    pub fn class(&mut self, class: Class<'_>) -> Vmt {
        let mut name = 0;
        if class.endless {
            name = self.name(class.name);
        }
        self.align();
        self.put(&[0; 4][..class.shift]);
        let cell = self.here();
        // The slots after the parent are those of the methods of `TObject`.
        let count = if class.modern { 22 } else { 19 };
        let vmt = cell + 4 * count as u32;
        if !class.endless {
            name = vmt + 4 * class.methods.len() as u32;
        }
        let mut slots = vec![0; count];
        slots[0] = vmt;
        slots[1] = class.interfaces;
        slots[5] = class.fields;
        slots[6] = class.method_table;
        slots[8] = name;
        slots[PARENT_SLOT - 1] = class.size;
        slots[PARENT_SLOT] = class.parent;
        for (back, &method) in class.inherited.iter().enumerate() {
            slots[count - 1 - back] = method;
        }
        for slot in slots {
            self.pointer(slot);
        }
        for &method in class.methods {
            self.pointer(method);
        }
        if !class.endless {
            self.name(class.name);
        }
        Vmt { vmt, cell }
    }

    fn name(&mut self, name: &[u8]) -> u32 {
        let at = self.put(&[name.len() as u8]);
        self.put(name);
        at
    }

    /// A table of published fields with the offset, the name and the class
    /// cell of each.
    pub fn fields(&mut self, fields: &[(u32, &str, u32)]) -> u32 {
        self.align();
        let classes = self.put(&(fields.len() as u16).to_le_bytes());
        for &(_, _, cell) in fields {
            self.pointer(cell);
        }
        let table = self.put(&(fields.len() as u16).to_le_bytes());
        self.pointer(classes);
        for (index, &(offset, name, _)) in fields.iter().enumerate() {
            self.dword(offset);
            self.put(&(index as u16).to_le_bytes());
            self.put(&[name.len() as u8]);
            self.put(name.as_bytes());
        }
        table
    }

    pub fn build(&self) -> Vec<u8> {
        let mut whole = self.clone();
        let exports = whole.build_exports();
        let imports = whole.build_imports();
        whole.assemble(exports, imports)
    }

    fn build_exports(&mut self) -> Option<(u32, u32)> {
        let module = self.module.clone()?;
        let exports = std::mem::take(&mut self.exports);
        self.align();
        let directory = self.here();
        self.put(&[0; 40]);
        let name = self.put(module.as_bytes());
        self.put(&[0]);
        let mut addresses = Vec::new();
        let mut names = Vec::new();
        for (index, (name, target)) in exports.iter().enumerate() {
            addresses.push(match target {
                Export::Address(rva) => *rva,
                Export::Forward(text) => {
                    let at = self.put(text.as_bytes());
                    self.put(&[0]);
                    at - BASE
                }
            });
            if let Some(name) = name {
                names.push((name.clone(), index as u16));
            }
        }
        // The size of the directory tells a forwarder from an address, and
        // covers the strings of the forwarders alone.
        let size = self.here() - directory;
        names.sort();
        let mut pointers = Vec::new();
        for (name, index) in &names {
            pointers.push((self.put(name.as_bytes()) - BASE, *index));
            self.put(&[0]);
        }
        self.align();
        let functions = self.here();
        for rva in &addresses {
            self.dword(*rva);
        }
        let name_table = self.here();
        for (rva, _) in &pointers {
            self.dword(*rva);
        }
        let ordinals = self.here();
        for (_, index) in &pointers {
            self.put(&index.to_le_bytes());
        }
        let at = (directory - BASE - TEXT_RVA) as usize;
        let mut field = |offset: usize, value: u32| put32(&mut self.text, at + offset, value);
        field(12, name - BASE);
        field(16, 1);
        field(20, addresses.len() as u32);
        field(24, pointers.len() as u32 + self.missing_names);
        field(28, functions - BASE);
        field(32, name_table - BASE);
        field(36, ordinals - BASE);
        Some((directory - BASE, size))
    }

    fn build_imports(&mut self) -> Option<(u32, u32)> {
        if self.imports.is_empty() {
            return None;
        }
        self.align();
        let directory = self.here();
        for [lookup, module, slot] in std::mem::take(&mut self.imports) {
            for field in [lookup - BASE, 0, 0, module - BASE, slot - BASE] {
                self.dword(field);
            }
        }
        self.put(&[0; 20]);
        Some((directory - BASE, self.here() - directory))
    }

    fn assemble(mut self, exports: Option<(u32, u32)>, imports: Option<(u32, u32)>) -> Vec<u8> {
        let text = std::mem::take(&mut self.text);
        let reloc_rva = (TEXT_RVA + text.len() as u32).next_multiple_of(0x1000);
        let relocations = std::mem::take(&mut self.relocations);
        let mut relocations: Vec<_> = relocations.into_iter().map(|rva| (rva, 3)).collect();
        relocations.append(&mut self.others);
        if self.fixed {
            relocations.clear();
        }
        relocations.sort_unstable();
        let mut reloc = Vec::new();
        for page in relocations.chunk_by(|a, b| a.0 & !0xfff == b.0 & !0xfff) {
            let mut words: Vec<u16> = page
                .iter()
                .map(|&(rva, kind)| kind << 12 | (rva & 0xfff) as u16)
                .collect();
            if self.backwards {
                words.reverse();
            }
            if !words.len().is_multiple_of(2) {
                words.push(0);
            }
            reloc.extend_from_slice(&(page[0].0 & !0xfff).to_le_bytes());
            reloc.extend_from_slice(&(8 + 2 * words.len() as u32).to_le_bytes());
            for word in words {
                reloc.extend_from_slice(&word.to_le_bytes());
            }
        }
        if self.damaged_relocations {
            reloc.extend_from_slice(&0x00ff_0000u32.to_le_bytes());
            reloc.extend_from_slice(&12u32.to_le_bytes());
            reloc.extend_from_slice(&[0, 0x30, 0, 0]);
        }
        let mut sections = vec![(&b".text"[..], TEXT_RVA, text, 0x6000_0020u32)];
        let mut end = reloc_rva;
        if !reloc.is_empty() {
            end += (reloc.len() as u32).next_multiple_of(0x1000);
        }
        let reloc_size = reloc.len() as u32;
        if reloc_size != 0 {
            sections.push((b".reloc", reloc_rva, reloc, 0x4200_0040));
        }
        for _ in 0..self.more_sections {
            sections.push((b".more", end, vec![0; 4], 0x4000_0040));
            end += 0x1000;
        }
        let directories = OPTIONAL + if self.wide { 112 } else { 96 };
        let table = directories + 16 * 8;
        let mut data = vec![0u8; HEADERS];
        data[..2].copy_from_slice(b"MZ");
        put32(&mut data, 0x3c, 0x80);
        data[0x80..0x84].copy_from_slice(b"PE\0\0");
        put16(&mut data, 0x84, 0x14c);
        put16(&mut data, 0x86, sections.len() as u16);
        put16(&mut data, 0x94, (table - OPTIONAL) as u16);
        let stripped = self.fixed && !self.unmarked;
        put16(&mut data, 0x96, 0x2102 | u16::from(stripped));
        put16(&mut data, OPTIONAL, if self.wide { 0x20b } else { 0x10b });
        put32(&mut data, OPTIONAL + if self.wide { 24 } else { 28 }, BASE);
        put32(&mut data, OPTIONAL + 32, 0x1000);
        put32(&mut data, OPTIONAL + 36, 0x200);
        put32(&mut data, OPTIONAL + 56, end);
        put32(&mut data, OPTIONAL + 60, HEADERS as u32);
        put32(&mut data, directories - 4, 16);
        for (index, directory) in [(0, exports), (1, imports)] {
            if let Some((rva, size)) = directory {
                put32(&mut data, directories + 8 * index, rva);
                put32(&mut data, directories + 8 * index + 4, size);
            }
        }
        if reloc_size != 0 {
            put32(&mut data, directories + 8 * 5, reloc_rva);
            put32(&mut data, directories + 8 * 5 + 4, reloc_size);
        }
        for (index, (name, rva, body, flags)) in sections.iter().enumerate() {
            let header = table + 40 * index;
            let raw = data.len().next_multiple_of(0x200);
            data[header..header + name.len()].copy_from_slice(name);
            put32(&mut data, header + 8, body.len() as u32);
            put32(&mut data, header + 12, *rva);
            put32(&mut data, header + 16, body.len() as u32);
            put32(&mut data, header + 20, raw as u32);
            put32(&mut data, header + 36, *flags);
            data.resize(raw, 0);
            data.extend_from_slice(body);
        }
        data
    }
}

/// An entry of an interface table, whose GUID is zero by default.
#[derive(Clone, Copy, Default)]
pub struct Interface {
    pub guid: [u8; 16],
    pub methods: u32,
    pub ioffset: u32,
    pub getter: u32,
    /// The cell of its type info. The table names the types when an entry
    /// has one.
    pub kind: u32,
}

/// Where the type info of a type is and the cell that points at it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Kind {
    pub info: u32,
    pub cell: u32,
}

impl Package {
    /// Relocated addresses, one after the other.
    pub fn table(&mut self, addresses: &[u32]) -> u32 {
        self.align();
        let table = self.here();
        for &address in addresses {
            self.pointer(address);
        }
        table
    }

    /// Code that ends in a jump to `target`.
    pub fn jump(&mut self, before: &[u8], target: u32) -> u32 {
        let code = self.put(before);
        self.put(&[0xe9]);
        let after = self.here() + 4;
        self.dword(target.wrapping_sub(after));
        code
    }

    pub fn interface_type(&mut self, name: &str, parent: u32, guid: [u8; 16]) -> Kind {
        self.align();
        let cell = self.here();
        let info = self.pointer(cell + 4) + 4;
        self.put(&[0x0f, name.len() as u8]);
        self.put(name.as_bytes());
        self.pointer(parent);
        // It has a GUID and descends from `IDispatch`.
        self.put(&[5]);
        self.put(&guid);
        Kind { info, cell }
    }

    /// The type info of the class at `vmt`, up to the address of the VMT.
    pub fn class_type(&mut self, name: &str, vmt: u32) -> Kind {
        self.align();
        let cell = self.here();
        let info = self.pointer(cell + 4) + 4;
        self.put(&[7, name.len() as u8]);
        self.put(name.as_bytes());
        self.pointer(vmt);
        Kind { info, cell }
    }

    /// A `dispinterface`.
    pub fn dispatch_type(&mut self, name: &str, parent: u32, guid: [u8; 16]) -> Kind {
        let kind = self.interface_type(name, parent, guid);
        let flags = kind.info + 2 + name.len() as u32 + 4;
        self.text[(flags - BASE - TEXT_RVA) as usize] = 7;
        kind
    }

    pub fn interfaces(&mut self, entries: &[Interface]) -> u32 {
        self.align();
        let table = self.dword(entries.len() as u32);
        for entry in entries {
            self.put(&entry.guid);
            self.pointer(entry.methods);
            self.dword(entry.ioffset);
            self.dword(entry.getter);
        }
        if entries.iter().any(|entry| entry.kind != 0) {
            for entry in entries {
                self.pointer(entry.kind);
            }
        }
        table
    }

    /// A table of methods with the code and the name of the published ones,
    /// which have no signature, and a record for each described one. The entry
    /// of each record is after the table.
    pub fn method_table(&mut self, published: &[(u32, &str)], described: &[Method<'_>]) -> u32 {
        self.align();
        let table = self.put(&(published.len() as u16).to_le_bytes());
        for &(code, name) in published {
            self.method_entry(&Method {
                name,
                code,
                ..Method::default()
            });
        }
        self.put(&(described.len() as u16).to_le_bytes());
        let first = self.here();
        for method in described {
            self.pointer(BASE);
            self.put(&method.flags.to_le_bytes());
            self.put(&method.index.to_le_bytes());
        }
        for (record, method) in (first..).step_by(8).zip(described) {
            let entry = self.method_entry(method);
            self.patch(record, entry);
        }
        table
    }

    fn method_entry(&mut self, method: &Method<'_>) -> u32 {
        let entry = self.put(&[0, 0]);
        self.pointer(method.code);
        self.name(method.name.as_bytes());
        if let Some((convention, result, params)) = method.signature {
            self.put(&[3, convention]);
            self.pointer(result);
            self.put(&[8, 0, params.len() as u8]);
            for &(flags, kind, place, name) in params {
                self.put(&[flags]);
                self.pointer(kind);
                self.put(&place.to_le_bytes());
                self.name(name.as_bytes());
                self.put(&[2, 0]);
            }
            // The attributes of the method.
            self.put(&[2, 0]);
        }
        let size = (self.here() - entry) as u16;
        let at = (entry - BASE - TEXT_RVA) as usize;
        self.text[at..at + 2].copy_from_slice(&size.to_le_bytes());
        entry
    }

    /// Writes `bytes` over those at `at`.
    pub fn overwrite(&mut self, at: u32, bytes: &[u8]) {
        let at = (at - BASE - TEXT_RVA) as usize;
        self.text[at..at + bytes.len()].copy_from_slice(bytes);
    }
}
