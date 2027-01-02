//! Class constructors that link an exception frame through `ClassCreate`, shared by the tests of
//! the search for that frame and of the answers about such a function. The test that includes
//! this has `locate_images` beside it.

#![allow(dead_code)]

use super::locate_images::{BASE, DATA_RVA, Pe, TEXT_RVA};

/// Where the import of `ClassCreate` has its slot.
pub const SLOT: u32 = DATA_RVA + 0x20;
pub const CLASS_CREATE: &str = "@System@@ClassCreate$qqrv";

/// What an instruction has of a place.
#[derive(Clone, Copy)]
enum Field {
    /// The distance to it, in one byte and in four.
    Short,
    Near,
    /// Its address.
    Address,
}

/// Code from the start of `.text`, with named places that an instruction may use before they are
/// set.
#[derive(Clone, Default)]
pub struct Code {
    bytes: Vec<u8>,
    places: Vec<(&'static str, u32)>,
    fields: Vec<(usize, Field, &'static str)>,
}

impl Code {
    pub fn here(&self) -> u32 {
        TEXT_RVA + self.bytes.len() as u32
    }

    /// The RVA of `place`.
    pub fn at(&self, place: &str) -> u32 {
        let found = self.places.iter().find(|(name, _)| *name == place);
        found.unwrap_or_else(|| panic!("no place {place}")).1
    }

    pub fn has(&self, place: &str) -> bool {
        self.places.iter().any(|(name, _)| *name == place)
    }

    pub fn place(&mut self, name: &'static str) -> &mut Self {
        assert!(!self.has(name), "{name} is set twice");
        self.places.push((name, self.here()));
        self
    }

    pub fn put(&mut self, bytes: &[u8]) -> &mut Self {
        self.bytes.extend_from_slice(bytes);
        self
    }

    fn field(&mut self, opcode: &[u8], field: Field, place: &'static str) -> &mut Self {
        self.put(opcode);
        self.fields.push((self.bytes.len(), field, place));
        let size = if matches!(field, Field::Short) { 1 } else { 4 };
        self.put(&[0; 4][..size])
    }

    pub fn short(&mut self, opcode: u8, to: &'static str) -> &mut Self {
        self.field(&[opcode], Field::Short, to)
    }

    pub fn call(&mut self, to: &'static str) -> &mut Self {
        self.field(&[0xe8], Field::Near, to)
    }

    pub fn jump(&mut self, to: &'static str) -> &mut Self {
        self.field(&[0xe9], Field::Near, to)
    }

    pub fn address(&mut self, opcode: &[u8], of: &'static str) -> &mut Self {
        self.field(opcode, Field::Address, of)
    }

    pub fn align(&mut self) -> &mut Self {
        while !self.bytes.len().is_multiple_of(16) {
            self.bytes.push(0xcc);
        }
        self
    }

    /// Where the code has the address of a place.
    pub fn addresses(&self) -> impl Iterator<Item = u32> {
        let fields = self.fields.iter();
        let addresses = fields.filter(|(_, field, _)| matches!(field, Field::Address));
        addresses.map(|&(offset, ..)| TEXT_RVA + offset as u32)
    }

    /// The code with every field filled.
    pub fn bytes(&self) -> Vec<u8> {
        let mut bytes = self.bytes.clone();
        for &(offset, field, place) in &self.fields {
            let to = self.at(place);
            let from = TEXT_RVA + offset as u32;
            match field {
                Field::Short => {
                    let distance = i64::from(to) - i64::from(from + 1);
                    bytes[offset] = i8::try_from(distance).unwrap() as u8;
                }
                Field::Near => {
                    let distance = to.wrapping_sub(from + 4);
                    bytes[offset..offset + 4].copy_from_slice(&distance.to_le_bytes());
                }
                Field::Address => {
                    let address = BASE as u32 + to;
                    bytes[offset..offset + 4].copy_from_slice(&address.to_le_bytes());
                }
            }
        }
        bytes
    }

    /// `ClassCreate` with the address of `handler` in the frame that it links, its own handler
    /// after it, and the other routines of the RTL, `any` and `again` as `HandleAnyException` and
    /// `RaiseAgain`.
    pub fn runtime(&mut self, handler: &'static str, any: &[u8], again: &[u8]) -> &mut Self {
        self.align()
            .place("create")
            // push edx; push ecx; push ebx; test dl, dl; jl over the next; call [eax-0Ch]
            .put(&[0x52, 0x51, 0x53, 0x84, 0xd2, 0x7c, 3, 0xff, 0x50, 0xf4])
            // xor edx, edx; lea ecx, [esp+10h]; mov ebx, fs:[edx]; mov [ecx], ebx
            .put(&[0x31, 0xd2, 0x8d, 0x4c, 0x24, 0x10])
            .put(&[0x64, 0x8b, 0x1a, 0x89, 0x19])
            // mov [ecx+8], ebp; mov dword [ecx+4], handler; mov [ecx+0Ch], eax
            .put(&[0x89, 0x69, 8])
            .address(&[0xc7, 0x41, 4], handler)
            .put(&[0x89, 0x41, 0x0c])
            // mov fs:[edx], ecx; pop ebx; pop ecx; pop edx; ret
            .put(&[0x64, 0x89, 0x0a, 0x5b, 0x59, 0x5a, 0xc3])
            .place("handler")
            .jump("any exception")
            // mov eax, [esp+2Ch]; mov eax, [eax+0Ch]; test eax, eax; je past the call of destroy
            .put(&[0x8b, 0x44, 0x24, 0x2c, 0x8b, 0x40, 0x0c])
            .put(&[0x85, 0xc0, 0x74, 0x0e])
            // mov ecx, [eax]; mov dl, 81h; push eax; call [ecx-4]; pop eax
            .put(&[0x8b, 8, 0xb2, 0x81, 0x50, 0xff, 0x51, 0xfc, 0x58])
            .call("destroy")
            .call("raise again")
            .put(&[0xc3]);
        self.align().place("any exception").put(any);
        self.align().place("raise again").put(again);
        // push eax; mov edx, [eax]; call [edx-1Ch]; pop eax; ret
        let after = &[0x50, 0x8b, 0x10, 0xff, 0x52, 0xe4, 0x58, 0xc3];
        self.align().place("after").put(after);
        for name in ["destroy", "raise", "handle finally", "other"] {
            self.align().place(name).put(&[0xc3]);
        }
        // pop ecx; push dword fs:[0]; mov fs:[0], esp; jmp ecx
        self.align()
            .place("link")
            .put(&[0x59, 0x64, 0xff, 0x35, 0, 0, 0, 0])
            .put(&[0x64, 0x89, 0x25, 0, 0, 0, 0, 0xff, 0xe1])
            .align()
    }

    /// The thunk of an import of `ClassCreate`, and the other routines that a constructor calls.
    pub fn imported(&mut self) -> &mut Self {
        self.align()
            .place("create")
            .put(&[0xff, 0x25])
            .put(&(BASE as u32 + SLOT).to_le_bytes());
        for name in ["after", "raise", "other"] {
            self.align().place(name).put(&[0xc3]);
        }
        self.align()
    }

    /// An image with the code. The constructor at `start` is exported, and the routines of the
    /// RTL that the code has are when `named`.
    pub fn image(&self, named: bool) -> Pe {
        let mut pe = Pe::new();
        pe.code(TEXT_RVA, &self.bytes());
        pe.export("@Unit1@TFoo@$bctr$qqrv", self.at("start"));
        let routines = [
            (CLASS_CREATE, "create"),
            ("@System@@HandleAnyException$qqrv", "any exception"),
            ("@System@@RaiseAgain$qqrv", "raise again"),
            ("@System@@RaiseExcept$qqrv", "raise"),
            ("@System@@HandleFinally$qqrv", "handle finally"),
            ("@System@@ClassDestroy$qqrv", "destroy"),
            ("@System@@AfterConstruction$qqrv", "after"),
        ];
        for (name, place) in routines {
            if named && self.has(place) {
                pe.export(name, self.at(place));
            }
        }
        pe
    }
}

/// Opens a try/finally whose handler is `handler`. A function that has one has EBP as its frame.
pub fn opens_a_frame(code: &mut Code, handler: &'static str) {
    // xor eax, eax; push ebp; push handler; push dword fs:[eax]; mov fs:[eax], esp
    code.put(&[0x33, 0xc0, 0x55]).address(&[0x68], handler);
    code.put(&[0x64, 0xff, 0x30, 0x64, 0x89, 0x20]);
}

/// Closes the frame of [`opens_a_frame`], with `nop` as its finally body. The places are those of
/// the handler, of the body and of what comes after.
pub fn closes_a_frame(code: &mut Code, [handler, body, next]: [&'static str; 3]) {
    // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; push next
    code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
    code.address(&[0x68], next).place(body).put(&[0x90, 0xc3]);
    code.place(handler).jump("handle finally").short(0xeb, body);
    code.place(next);
}

/// `pop dword fs:[0]; add esp, 0Ch`.
pub const CLOSING: [u8; 10] = [0x64, 0x8f, 0x05, 0, 0, 0, 0, 0x83, 0xc4, 0x0c];

/// `test dl, dl; je body; add esp, -10h; call create`, and `body`.
pub fn opening(code: &mut Code) {
    code.place("test").put(&[0x84, 0xd2]).short(0x74, "body");
    code.place("room").put(&[0x83, 0xc4, 0xf0]);
    code.call("create").place("body");
}

/// `test bl, bl; je end; mov eax, esi; call after`, then [`CLOSING`], and `end`.
pub fn closing(code: &mut Code) {
    code.put(&[0x84, 0xdb]).short(0x74, "end");
    code.put(&[0x8b, 0xc6]).call("after");
    code.place("unlink").put(&CLOSING).place("end");
}

/// A constructor with `body` between its halves. It keeps the flag in BL and the object in ESI.
pub fn constructor(code: &mut Code, body: impl FnOnce(&mut Code)) {
    // push ebx; push esi
    code.place("start").put(&[0x53, 0x56]);
    opening(code);
    // mov bl, dl; mov esi, eax
    code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
    body(code);
    closing(code);
    // mov eax, esi; pop esi; pop ebx; ret
    code.put(&[0x8b, 0xc6, 0x5e, 0x5b, 0xc3]);
}
