//! An image that every command answers something about.

use super::class_images::{BASE, Class, Package, SECTIONS, put32};

/// The addresses of [`probe`], in hexadecimal.
pub struct Probe {
    pub package: Package,
    pub dispatch: String,
    pub jump: String,
    pub call: String,
    /// A call through what the function received.
    pub received: String,
    /// The lookup entry of the import.
    pub lookup: u32,
}

impl Probe {
    /// One command of every name, each with an answer.
    pub fn commands(&self) -> Vec<Vec<&str>> {
        vec![
            vec!["strings", "{file}"],
            vec!["str", "{file}", "Hello"],
            vec!["calls", "{file}", &self.dispatch],
            vec!["flags", "{file}"],
            vec!["dfm", "{file}"],
            vec!["dfm", "{file}", "--events"],
            vec!["vmt", "{file}"],
            vec!["vmt", "{file}", "--names"],
            vec!["enum", "{file}", "TColor"],
            vec!["case", "{file}", &self.jump],
            vec!["fingerprint", "{file}", &self.dispatch],
            vec!["vcall", "{file}", &self.call],
            vec!["vcall", "{file}", &self.received],
        ]
    }
}

/// An image that every command answers something about.
pub fn probe() -> Probe {
    let mut package = Package::new("Probe.bpl");
    package.put(&[0xff, 0xff, 0xff, 0xff, 5, 0, 0, 0]);
    let literal = package.put(b"Hello\0");
    let slot = package.import("Other.bpl", "Beep");
    // An import thunk.
    package.put(&[0xff, 0x25]);
    package.pointer(slot);
    // push ebp; mov ebp, esp; mov eax, literal; pop ebp; ret
    let dispatch = package.put(&[0x55, 0x8b, 0xec, 0xb8]);
    package.pointer(literal);
    package.put(&[0x5d, 0xc3]);
    package.export("Dispatch", dispatch);
    // call Dispatch; mov eax, [eax]; call [eax + 4]; ret
    let caller = package.put(&[0xe8]);
    package.dword(dispatch.wrapping_sub(caller + 5));
    package.put(&[0x8b, 0x00]);
    let call = package.put(&[0xff, 0x50, 0x04, 0xc3]);
    package.export("Caller", caller);
    package.align();
    // mov edx, [eax]; call [edx + 4]; ret
    let receiver = package.put(&[0x8b, 0x10]);
    let received = package.put(&[0xff, 0x52, 0x04, 0xc3]);
    // call receiver; ret
    let passer = package.put(&[0xe8]);
    package.dword(receiver.wrapping_sub(passer + 5));
    package.put(&[0xc3]);
    package.export("Passer", passer);
    let jump = case_of_two(&mut package, "Cases", &[0xc3]);
    // The type info of `TColor = (clRed, clBlue)`.
    package.put(b"\x03\x06TColor\x01\0\0\0\0\x01\0\0\0\0\0\0\0\x05clRed\x06clBlue\x00");
    let table = package.method_table(&[(dispatch, "Click")], &[]);
    package.class(Class {
        name: b"TThing",
        method_table: table,
        size: 8,
        ..Class::default()
    });
    Probe {
        package,
        dispatch: format!("{dispatch:x}"),
        jump: format!("{jump:x}"),
        call: format!("{call:x}"),
        received: format!("{received:x}"),
        lookup: slot - 8,
    }
}

/// An exported function that jumps through a table of two entries, and what
/// it runs for the other values. Returns the address of the jump.
pub fn case_of_two(package: &mut Package, name: &str, other: &[u8]) -> u32 {
    package.align();
    // push ebp; mov ebp, esp; cmp eax, 1; ja other; jmp [eax * 4 + table]
    let start = package.put(&[0x55, 0x8b, 0xec, 0x83, 0xf8, 0x01, 0x77, 0x08]);
    let jump = package.put(&[0xff, 0x24, 0x85]);
    package.pointer(jump + 8);
    package.put(&[0xc3]);
    let table = package.here();
    assert_eq!(table, jump + 8);
    package.export(name, start);
    package.pointer(table + 8);
    package.pointer(table + 9);
    package.put(&[0xc3, 0xc3]);
    let at = package.put(other);
    let short = (at - jump) as u8;
    package.overwrite(jump - 1, &[short]);
    jump
}

/// A form with an event, which the method `Click` handles.
pub const FORM: &[u8] = b"TPF0\x06TForm1\x05Form1\x07OnClick\x07\x05Click\0\0";
/// The class name is longer than the resource.
pub const DAMAGED_FORM: &[u8] = b"TPF0\xffTForm2";
/// Where the resource directory is in the data directories.
pub const RESOURCES: usize = SECTIONS - 16 * 8 + 2 * 8;
/// Past the end of every image of these tests.
pub const OUTSIDE: u32 = 0x7000_0000;

/// The image of `package` with one RCDATA resource for each of `forms`, or
/// one that is outside the image for `None`.
pub fn with_forms(mut package: Package, forms: &[Option<&[u8]>]) -> Vec<u8> {
    let forms: Vec<_> = forms
        .iter()
        .map(|form| form.map(|form| (package.put(form) - BASE, form.len() as u32)))
        .collect();
    with_resources(package, 10, &forms)
}

/// The image of `package` with resources of the type `kind`, each with its
/// RVA and its size, or outside the image for `None`.
pub fn with_resources(mut package: Package, kind: u32, bodies: &[Option<(u32, u32)>]) -> Vec<u8> {
    package.align();
    let directory = package.here();
    let count = bodies.len() as u32;
    let header = |package: &mut Package, count: u32| {
        package.put(&[0; 12]);
        package.dword(count << 16);
    };
    // One type, then its names, then the language and the body of each.
    header(&mut package, 1);
    package.dword(kind);
    package.dword(0x8000_0018);
    header(&mut package, count);
    let first = 0x18 + 0x10 + 8 * count;
    for at in 0..count {
        package.dword(at + 1);
        package.dword(0x8000_0000 | (first + at * 0x28));
    }
    for (at, body) in bodies.iter().enumerate() {
        header(&mut package, 1);
        package.dword(0x409);
        package.dword(first + at as u32 * 0x28 + 0x18);
        let (rva, size) = body.unwrap_or((OUTSIDE, 16));
        for field in [rva, size, 0, 0] {
            package.dword(field);
        }
    }
    let size = package.here() - directory;
    let mut data = package.build();
    put32(&mut data, RESOURCES, directory - BASE);
    put32(&mut data, RESOURCES + 4, size);
    data
}
