//! The images of the robustness test, built in code. The crate root that
//! includes this module declares `class_images`, `exception_images`,
//! `locate_images` and `table_images` next to it.

use crate::class_images::{self, BASE, Class, Package, put32};
use crate::{exception_images, locate_images, table_images};

/// The literals and calls that the package builder does not write.
fn short(package: &mut Package, text: &str) {
    package.put(&[text.len() as u8]);
    package.put(text.as_bytes());
}

fn call(package: &mut Package, target: u32) {
    let next = package.here() + 5;
    package.put(&[0xe8]);
    package.dword(target.wrapping_sub(next));
}

/// A Delphi 2009 string literal, header and terminator included.
fn ustring(package: &mut Package, text: &str) -> u32 {
    package.align();
    package.put(&[0xb0, 0x04, 2, 0]);
    package.dword(u32::MAX);
    package.dword(text.encode_utf16().count() as u32);
    let va = package.here();
    for unit in text.encode_utf16() {
        package.put(&unit.to_le_bytes());
    }
    package.put(&[0, 0]);
    va
}

fn astring(package: &mut Package, text: &[u8]) -> u32 {
    package.align();
    package.dword(u32::MAX);
    package.dword(text.len() as u32);
    let va = package.put(text);
    package.put(&[0]);
    va
}

fn put16(data: &mut [u8], at: usize, value: u16) {
    data[at..at + 2].copy_from_slice(&value.to_le_bytes());
}

fn dfm_short(out: &mut Vec<u8>, text: &str) {
    out.push(text.len() as u8);
    out.extend_from_slice(text.as_bytes());
}

fn dfm_prop(out: &mut Vec<u8>, name: &str, value: &[u8]) {
    dfm_short(out, name);
    out.extend_from_slice(value);
}

fn dfm_string(kind: u8, text: &str) -> Vec<u8> {
    let mut v = vec![kind];
    if kind == 6 || kind == 7 {
        dfm_short(&mut v, text);
    } else if kind == 18 {
        v.extend_from_slice(&(text.encode_utf16().count() as u32).to_le_bytes());
        for unit in text.encode_utf16() {
            v.extend_from_slice(&unit.to_le_bytes());
        }
    } else {
        v.extend_from_slice(&(text.len() as u32).to_le_bytes());
        v.extend_from_slice(text.as_bytes());
    }
    v
}

/// One form with a value of every binary type, a collection, a child and an
/// inline frame.
fn form() -> Vec<u8> {
    let mut f = b"TPF0".to_vec();
    dfm_short(&mut f, "TMainForm");
    dfm_short(&mut f, "MainForm");
    dfm_prop(&mut f, "Left", &[2, 8]);
    dfm_prop(&mut f, "Width", &[3, 0x40, 0x01]);
    dfm_prop(&mut f, "Tag", &[4, 1, 2, 3, 4]);
    dfm_prop(&mut f, "Big", &[19, 1, 2, 3, 4, 5, 6, 7, 8]);
    dfm_prop(&mut f, "Ext", &[5, 0, 0, 0, 0, 0, 0, 0, 0xc0, 0x00, 0x40]);
    dfm_prop(&mut f, "Money", &[16, 0x10, 0x27, 0, 0, 0, 0, 0, 0]);
    dfm_prop(&mut f, "Real", &[15, 0, 0, 0x80, 0x3f]);
    dfm_prop(&mut f, "Date", &[17, 0, 0, 0, 0, 0, 0, 0xf0, 0x3f]);
    dfm_prop(&mut f, "Caption", &dfm_string(6, "Pedido 'novo'"));
    dfm_prop(&mut f, "Hint", &dfm_string(12, "hint"));
    dfm_prop(&mut f, "Wide", &dfm_string(18, "ação"));
    dfm_prop(&mut f, "Utf", &dfm_string(20, "utf"));
    dfm_prop(&mut f, "Kind", &dfm_string(7, "bkOk"));
    dfm_prop(&mut f, "Flag", &[9]);
    dfm_prop(&mut f, "Nil", &[13]);
    dfm_prop(&mut f, "Data", &[10, 4, 0, 0, 0, 1, 2, 3, 4]);
    dfm_prop(&mut f, "Style", &[11, 3, b'f', b's', b'A', 0]);
    dfm_prop(&mut f, "Lines", &[1, 6, 1, b'a', 6, 1, b'b', 0]);
    dfm_prop(&mut f, "OnCreate", &dfm_string(7, "FormCreate"));
    let mut items = vec![14u8, 2, 1, 1];
    dfm_prop(&mut items, "Name", &dfm_string(6, "x"));
    dfm_prop(&mut items, "OnGetText", &dfm_string(7, "GetText"));
    items.push(0);
    items.push(0);
    dfm_prop(&mut f, "Columns", &items);
    f.push(0);
    dfm_short(&mut f, "TButton");
    dfm_short(&mut f, "Button1");
    dfm_prop(&mut f, "OnClick", &dfm_string(7, "ButtonClick"));
    f.extend_from_slice(&[0, 0]);
    f.push(0xf4);
    dfm_short(&mut f, "TFrame1");
    dfm_short(&mut f, "Frame1");
    dfm_prop(&mut f, "BeforePost", &dfm_string(7, "Missing"));
    f.extend_from_slice(&[0, 0]);
    f.push(0);
    f
}

fn string_block() -> Vec<u8> {
    let mut block = Vec::new();
    for index in 0..16 {
        if index < 3 {
            let text = ["Nenhum registro", "Erro: %s", "tab\there"][index];
            block.extend_from_slice(&(text.encode_utf16().count() as u16).to_le_bytes());
            for unit in text.encode_utf16() {
                block.extend_from_slice(&unit.to_le_bytes());
            }
        } else {
            block.extend_from_slice(&[0, 0]);
        }
    }
    block
}

/// A resource section with one RCDATA form and one string table block.
fn resources(rva: u32, forms: &[(Vec<u8>, &str)], strings: &[u8]) -> Vec<u8> {
    let count = forms.len();
    let root = 16 + 2 * 8;
    let names = root + 16 + 8 * count;
    let string_dir = names + 24 * count;
    let data_entries = string_dir + 24 + 24;
    let mut name_at = data_entries + 16 * (count + 1);
    let mut names_bytes = Vec::new();
    let mut name_offsets = Vec::new();
    for (_, name) in forms {
        name_offsets.push(name_at);
        let units: Vec<u16> = name.encode_utf16().collect();
        names_bytes.extend_from_slice(&(units.len() as u16).to_le_bytes());
        for unit in &units {
            names_bytes.extend_from_slice(&unit.to_le_bytes());
        }
        name_at += 2 + 2 * units.len();
    }
    let mut payload_at = name_at.next_multiple_of(4);
    let mut body = vec![0u8; payload_at];
    put16(&mut body, 14, 2);
    put32(&mut body, 16, 6);
    put32(&mut body, 20, 0x8000_0000 | string_dir as u32);
    put32(&mut body, 24, 10);
    put32(&mut body, 28, 0x8000_0000 | root as u32);
    put16(&mut body, root + 12, count as u16);
    for (index, (form, _)) in forms.iter().enumerate() {
        let entry = root + 16 + 8 * index;
        let language = names + 24 * index;
        let data = data_entries + 16 * index;
        put32(&mut body, entry, 0x8000_0000 | name_offsets[index] as u32);
        put32(&mut body, entry + 4, 0x8000_0000 | language as u32);
        put16(&mut body, language + 14, 1);
        put32(&mut body, language + 16, 0x409);
        put32(&mut body, language + 20, data as u32);
        put32(&mut body, data, rva + payload_at as u32);
        put32(&mut body, data + 4, form.len() as u32);
        body.resize(payload_at, 0);
        body.extend_from_slice(form);
        payload_at = body.len().next_multiple_of(4);
    }
    put16(&mut body, string_dir + 14, 1);
    put32(&mut body, string_dir + 16, 1);
    put32(
        &mut body,
        string_dir + 20,
        0x8000_0000 | (string_dir + 24) as u32,
    );
    put16(&mut body, string_dir + 24 + 14, 1);
    put32(&mut body, string_dir + 24 + 16, 0x409);
    let data = data_entries + 16 * count;
    put32(&mut body, string_dir + 24 + 20, data as u32);
    body.resize(payload_at, 0);
    put32(&mut body, data, rva + payload_at as u32);
    put32(&mut body, data + 4, strings.len() as u32);
    body.extend_from_slice(strings);
    body[data_entries + 16 * (count + 1)..name_at].copy_from_slice(&names_bytes);
    body
}

/// Exports, imports, literals, a resourcestring, RTTI of an enumerated type,
/// classes with published methods and fields, a case jump, direct calls,
/// a form, the `others` and a string table.
fn delphi(others: &[(Vec<u8>, &str)]) -> Vec<u8> {
    let mut p = Package::new("unit1.bpl");
    let get_text = p.put(b"\x55\x8b\xec\x33\xc0\x5d\xc3\x90");
    let click = p.here();
    p.put(b"\x55\x8b\xec\x50");
    call(&mut p, get_text);
    p.put(b"\x58\x5d\xc3");
    p.align();
    let create = p.here();
    p.put(b"\x55\x8b\xec\x53\x56\x8b\xf2\x8b\xd8\xba");
    let literal_slot = p.pointer(BASE + 0x1000);
    call(&mut p, click);
    p.put(&[0xb8]);
    let ansi_slot = p.pointer(BASE + 0x1000);
    p.put(b"\x5e\x5b\x5d\xc3");
    p.align();
    // A case over six values.
    let cased = p.here();
    p.put(b"\x55\x8b\xec\x83\xf8\x05\x0f\x87");
    let ja = p.dword(0);
    p.put(&[0xff, 0x24, 0x85]);
    let table_slot = p.pointer(BASE + 0x1000);
    p.align();
    let table = p.here();
    let arm_slots: Vec<u32> = (0..6).map(|_| p.pointer(BASE + 0x1000)).collect();
    let arm_a = p.put(b"\xb8\x01\x00\x00\x00\x5d\xc3");
    let arm_b = p.here();
    call(&mut p, create);
    p.put(b"\x5d\xc3");
    let default = p.put(b"\x33\xc0\x5d\xc3");
    p.patch(ja, default.wrapping_sub(ja + 4));
    p.leave_unrelocated(ja);
    p.patch(table_slot, table);
    for (i, slot) in arm_slots.into_iter().enumerate() {
        p.patch(slot, [arm_a, arm_b][i % 2]);
    }
    let literal = ustring(&mut p, "Nenhum registro encontrado");
    let ansi = astring(&mut p, b"SELECT * FROM T001");
    p.patch(literal_slot, literal);
    p.patch(ansi_slot, ansi);

    // tkEnumeration with its base type cell.
    p.align();
    let enum_info = p.put(&[3]);
    short(&mut p, "TFieldKind");
    p.put(&[1]);
    p.dword(0);
    p.dword(2);
    let base_slot = p.pointer(BASE + 0x1000);
    for text in ["fkData", "fkLookup", "fkCalculated", "Unit1"] {
        short(&mut p, text);
    }
    p.align();
    let enum_cell = p.pointer(enum_info);
    p.patch(base_slot, enum_cell);

    p.align();
    let methods = p.put(&3u16.to_le_bytes());
    for (name, code) in [
        ("FormCreate", create),
        ("ButtonClick", click),
        ("GetText", get_text),
    ] {
        p.put(&(7 + name.len() as u16).to_le_bytes());
        p.pointer(code);
        short(&mut p, name);
    }
    p.align();
    let button = p.class(Class {
        name: b"TButton",
        modern: true,
        methods: &[get_text],
        ..Class::default()
    });
    let fields = p.fields(&[(0x30, "Button1", button.cell)]);
    p.align();
    let interfaces = p.dword(1);
    p.put(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]);
    p.dword(0);
    p.dword(0x20);
    p.dword(0);
    let form_class = p.class(Class {
        name: b"TForm",
        modern: true,
        methods: &[get_text, click],
        ..Class::default()
    });
    let main = p.class(Class {
        name: b"TMainForm",
        parent: form_class.cell,
        interfaces,
        fields,
        modern: true,
        methods: &[create, click],
        ..Class::default()
    });
    // The table of published methods, which the builder does not set.
    p.patch(main.cell + 4 * 6, methods);
    p.align();
    let slot = p.import("rtl.bpl", "@System@@LStrClr$qqrpv");
    p.align();
    let thunk = p.put(&[0xff, 0x25]);
    p.pointer(slot);

    for (name, va) in [
        ("@Unit1@TMainForm@ButtonClick$qqrp14System@TObject", click),
        ("@Unit1@TMainForm@FormCreate$qqrp14System@TObject", create),
        ("@Unit1@Cased$qqri", cased),
        ("@Unit1@GetText$qqrv", get_text),
        ("@Unit1@_SNoRecord", literal),
        ("@Unit1@Thunk$qqrv", thunk),
    ] {
        p.export(name, va);
    }
    p.align();
    let at = p.here() - BASE;
    let mut forms = vec![(form(), "TMAINFORM")];
    forms.extend_from_slice(others);
    let rsrc = resources(at, &forms, &string_block());
    p.put(&rsrc);
    let mut data = p.build();
    // The resource directory, after those of the exports and the imports.
    let directory = class_images::SECTIONS - 16 * 8 + 8 * 2;
    put32(&mut data, directory, at);
    put32(&mut data, directory + 4, rsrc.len() as u32);
    data
}

/// Two levels of a `case` through jump tables.
fn tables() -> Vec<u8> {
    use table_images::*;
    let mut text = Text::new();
    text.at(0x1100, &[0x55, 0x8b, 0xec, 0x83, 0xf8, 0x05]);
    text.short(0x1106, 0x77, 0x1140);
    let mut load = vec![0x8a, 0x80];
    load.extend_from_slice(&(BASE + 0x1130).to_le_bytes());
    text.at(0x1108, &load);
    text.table_jump(0x110e, 0x85, 0x1118);
    text.table(0x1118, &[0x1138, 0x113a, 0x113c]);
    text.at(0x1130, &[0, 1, 2, 0, 1, 2]);
    for arm in [0x1138, 0x113a, 0x113c] {
        text.short(arm, 0xeb, 0x1140);
    }
    text.at(0x1140, &[0x5d, 0xc3]);
    image(&text, Some(&[0x110a, 0x1111, 0x1118, 0x111c, 0x1120]))
}

/// Nested `finally` and `except` frames with RTL routines of no name.
fn exceptions() -> Vec<u8> {
    use exception_images::*;
    let mut code = Code::new(Mode::Signature);
    code.at(0x1000, &[0x55, 0x8b, 0xec, 0x33, 0xc0]);
    let outer = finally(&mut code, 0x1005, Terminal::Ret, |code, pc| {
        let inner = except(
            code,
            pc,
            Rtl::HandleAnyException,
            |code, pc| code.call(pc, TEXT_RVA + 0x800),
            |code, pc| code.call_rtl(pc, Rtl::RaiseAgain),
        );
        inner.cont
    });
    code.at(outer.cont, &[0x5d, 0xc3]);
    image(&code, None)
}

/// Many exported functions, each one calling the next, so that the order in
/// which the code index takes its starts has something to change.
fn many_functions() -> Vec<u8> {
    let mut pe = locate_images::Pe::new();
    for index in 0..80u32 {
        let rva = locate_images::TEXT_RVA + 16 * index;
        // push ebp; mov ebp, esp; call the next one; pop ebp; ret
        let next = if index == 79 { 5u32.wrapping_neg() } else { 8 };
        let mut code = vec![0x55, 0x8b, 0xec, 0xe8];
        code.extend_from_slice(&next.to_le_bytes());
        code.extend_from_slice(&[0x5d, 0xc3]);
        pe.code(rva, &code);
        pe.export(&format!("@Unit@Proc{index:03}$qqrv"), rva);
    }
    // Without a relocation, the pointer search of `calls` reads the code again
    // and stops too, which hides a branch scan that does not say it stopped.
    pe.pointer(
        locate_images::TEXT_RVA + 0x600,
        locate_images::TEXT_RVA + 16 * 40,
    );
    pe.build()
}

/// Classes below a class of another module, with an interface table.
fn classes() -> Vec<u8> {
    let mut package = Package::new("app.bpl");
    let parent = package.import("lib.bpl", "@Lib@TBase@");
    let method = package.method();
    package.export("@App@TMine@Run$qqrv", method);
    let interfaces = package.dword(1);
    package.put(&[7; 16]);
    let table = package.dword(0);
    package.dword(12);
    package.dword(0);
    package.patch(table, method);
    let base = package.class(Class {
        name: b"TObject",
        parent,
        methods: &[method, method],
        ..Class::default()
    });
    package.class(Class {
        name: b"TMine",
        parent: base.cell,
        interfaces,
        modern: true,
        methods: &[method],
        ..Class::default()
    });
    package.export("@App@TMine@", base.vmt);
    package.build()
}

/// [`delphi`] with control and formatting characters inside the names and the
/// texts that the commands print, one of them the name of a form that does not
/// read.
pub fn hostile_names() -> Vec<u8> {
    let mut data = delphi(&[(b"TPF0".to_vec(), "T\u{1b}\u{202e}FORM")]);
    let names: [&[u8]; 9] = [
        b"TButton",
        b"TMainForm",
        b"FormCreate",
        b"Button1",
        b"TFieldKind",
        b"fkData",
        b"Nenhum",
        b"SELECT",
        b"Caption",
    ];
    for (at, name) in names.iter().enumerate() {
        let bad = [0x1b, 0x07, 0x7f][at % 3];
        let found: Vec<usize> = (0..data.len() - name.len())
            .filter(|&i| data[i..].starts_with(name))
            .collect();
        for i in found {
            data[i + 2] = bad;
        }
    }
    // A right-to-left override inside the UTF-16 texts.
    let wide: Vec<u8> = "Nenhum".encode_utf16().flat_map(u16::to_le_bytes).collect();
    let found: Vec<usize> = (0..data.len() - wide.len())
        .filter(|&i| data[i..].starts_with(&wide))
        .collect();
    for i in found {
        data[i + 4..i + 6].copy_from_slice(&0x202eu16.to_le_bytes());
    }
    data
}

/// Every seed by name.
pub fn all() -> Vec<(&'static str, Vec<u8>)> {
    vec![
        ("delphi", delphi(&[])),
        ("hostile-names", hostile_names()),
        ("tables", tables()),
        ("exceptions", exceptions()),
        ("many-functions", many_functions()),
        ("classes", classes()),
    ]
}
