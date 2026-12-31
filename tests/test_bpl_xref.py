"""Tests for bin/bpl-xref against small 32-bit PE files built here.

Each fixture is a Delphi-like image assembled byte by byte, with code holding string
and record references, an import thunk, AnsiString literals, VMTs with published
methods and fields, form and string table resources, exports and a relocation
table. Run with `python3 -m unittest discover -s tests`. Needs pefile.
"""
import importlib.machinery
import importlib.util
import json
import os
import struct
import subprocess
import sys
import tempfile
import unittest

try:
    import pefile
except ImportError:
    raise unittest.SkipTest("bpl-xref needs the pefile module")

BPL_XREF = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "bpl-xref")

IMAGE_BASE = 0x400000
TEXT_RVA, DATA_RVA, RSRC_RVA, RELOC_RVA = 0x1000, 0x2000, 0x3000, 0x4000
RT_STRING, RT_RCDATA = 6, 10

# Code layout, as offsets in .text. Every function starts with push ebp; mov ebp, esp.
F_POST, F_SAVE, F_SHOW, F_CANCEL, THUNK = 0x10, 0x40, 0x60, 0x80, 0xC0
VA_POST, VA_SAVE, VA_SHOW, VA_CANCEL = (IMAGE_BASE + TEXT_RVA + f for f in (F_POST, F_SAVE, F_SHOW, F_CANCEL))
# Post loads the literal with mov edx at +3 and the record with mov eax at +8, each imm32 one byte later.
REF_LITERAL, REF_RECORD = VA_POST + 4, VA_POST + 9

LITERAL = "Pedido – cancelado"     # the dash is 0x96 in cp1252, a control character in latin-1
BAD_LITERAL = b"a\x81b"                  # 0x81 is undefined in cp1252
CAPTION = "Edição – pedido"
FIRST_STRING_ID = 65520                  # string table block 4096 holds IDs 65520 to 65535


class Section:
    def __init__(self, rva):
        self.rva = rva
        self.buf = bytearray()
        self.relocs = []

    @property
    def va(self):
        return IMAGE_BASE + self.rva + len(self.buf)

    def align(self, n=4, fill=b"\0"):
        self.buf += fill * (-len(self.buf) % n)

    def pad_to(self, off):
        self.buf += b"\xcc" * (off - len(self.buf))

    def put(self, raw):
        va = self.va
        self.buf += raw
        return va

    def u16(self, value):
        return self.put(struct.pack("<H", value))

    def u32(self, value):
        return self.put(struct.pack("<I", value))

    def ptr(self, va):
        """Write an absolute address, relocated unless it is zero."""
        if va:
            self.relocs.append(self.rva + len(self.buf))
        return self.u32(va)


def short_string(text):
    raw = text.encode("cp1252")
    return bytes([len(raw)]) + raw


def ansi_literal(data, raw):
    """Write a Delphi AnsiString literal (refcount -1, length, text, NUL) and return its text address."""
    data.align()
    data.u32(0xFFFFFFFF)
    data.u32(len(raw))
    return data.put(raw + b"\0")


def imports(data, dll, names):
    """Write an import table for one DLL and return (directory rva, size, {name: IAT slot address})."""
    hints = []
    for name in names:
        data.align(2)
        hints.append(data.va - IMAGE_BASE)
        data.put(b"\0\0" + name.encode() + b"\0")
    dll_rva = data.put(dll.encode() + b"\0") - IMAGE_BASE
    data.align()
    lookup = data.va - IMAGE_BASE
    for h in hints + [0]:
        data.u32(h)
    iat = data.va
    slots = {}
    for name, h in zip(names, hints):
        slots[name] = data.u32(h)
    data.u32(0)
    desc = data.va - IMAGE_BASE
    data.put(struct.pack("<5I", lookup, 0, 0, dll_rva, iat - IMAGE_BASE))
    data.put(b"\0" * 20)
    return desc, 40, slots


def vmt(data, name, parent_cell=0, methods=(), fields=(), field_types=(), slot_count=19, virtuals=(), size=0x3B0,
        intf_table=0):
    """Write a VMT and its tables. Returns (VMT address, class cell).

    slot_count is the number of dwords before the VMT, 19 up to Delphi 2007
    and 22 from Delphi 2009 on. The first eleven keep their order in both.
    The class cell is the vmtSelfPtr slot, which holds the VMT address, the
    way Delphi refers to a class defined in the same module. virtuals are
    the addresses of the virtual methods, from slot 0 on. intf_table is the
    address of the interface table, in slot 1.
    """
    name_va = data.put(short_string(name))
    method_table = field_table = 0
    if methods:
        method_table = data.u16(len(methods))
        for method, code in methods:
            data.u16(2 + 4 + 1 + len(method))
            data.ptr(code)
            data.put(short_string(method))
    if fields:
        class_table = data.u16(len(field_types))
        for cell in field_types:
            data.ptr(cell)
        field_table = data.u16(len(fields))
        data.ptr(class_table)
        for offset, index, field in fields:
            data.u32(offset)
            data.u16(index)
            data.put(short_string(field))
    data.align()
    cell = data.va
    address = cell + 4 * slot_count
    slots = [0] * slot_count
    slots[0], slots[1], slots[5], slots[6], slots[8], slots[9], slots[10] = (
        address, intf_table, field_table, method_table, name_va, size, parent_cell)
    for value in slots:
        data.ptr(value)
    for code in virtuals:
        data.ptr(code)
    if not virtuals:
        data.u32(0)
    return address, cell


def exports(data, dll, symbols):
    """Write an export directory for {name: address} and return (rva, size)."""
    names = sorted(symbols)
    name_rvas = [data.put(n.encode() + b"\0") - IMAGE_BASE for n in names]
    dll_rva = data.put(dll.encode() + b"\0") - IMAGE_BASE
    data.align()
    functions = data.va - IMAGE_BASE
    for n in names:
        data.u32(symbols[n] - IMAGE_BASE)
    name_table = data.va - IMAGE_BASE
    for r in name_rvas:
        data.u32(r)
    ordinals = data.va - IMAGE_BASE
    for i in range(len(names)):
        data.u16(i)
    data.align()
    start = data.va - IMAGE_BASE
    data.put(struct.pack("<IIHHIIIIIII", 0, 0, 0, 0, dll_rva, 1, len(names), len(names),
                         functions, name_table, ordinals))
    return start, 40


def dfm_object(cls, name, props=(), children=()):
    return short_string(cls) + short_string(name) + b"".join(props) + b"\0" + b"".join(children) + b"\0"


def dfm_string(name, text):
    return short_string(name) + b"\x06" + short_string(text)


def dfm_ident(name, ident):
    return short_string(name) + b"\x07" + short_string(ident)


def dfm_int(name, value):
    return short_string(name) + b"\x03" + struct.pack("<h", value)


def dfm_collection(name, items):
    """A collection property whose items are lists of properties."""
    return short_string(name) + b"\x0e" + b"".join(b"\x01" + b"".join(i) + b"\0" for i in items) + b"\0"


def string_block(texts):
    """One string table resource, 16 length-prefixed UTF-16 strings with the unused ones empty."""
    texts = list(texts) + [""] * (16 - len(texts))
    return b"".join(struct.pack("<H", len(t)) + t.encode("utf-16-le") for t in texts)


def resources(tree):
    """Build a .rsrc section for {type id: {name or id: bytes or {language: bytes}}}.

    Plain bytes get language 0x416.
    """
    def ordered(entries):
        named = sorted((k for k in entries if isinstance(k, str)), key=str.upper)
        return named + sorted(k for k in entries if isinstance(k, int))

    tree = {t: {k: v if isinstance(v, dict) else {0x416: v} for k, v in entries.items()} for t, entries in tree.items()}
    types = sorted(tree)
    off = 16 + 8 * len(types)
    type_off, lang_off, entry_off, name_off, blob_off = {}, {}, {}, {}, {}
    for t in types:
        type_off[t] = off
        off += 16 + 8 * len(tree[t])
    keys = [(t, k) for t in types for k in ordered(tree[t])]
    blobs = [(t, k, lang) for t, k in keys for lang in sorted(tree[t][k])]
    for t, k in keys:
        lang_off[(t, k)] = off
        off += 16 + 8 * len(tree[t][k])
    for blob in blobs:
        entry_off[blob] = off
        off += 16
    for t, k in keys:
        if isinstance(k, str):
            name_off[(t, k)] = off
            off += 2 + 2 * len(k)
    off += -off % 4
    for t, k, lang in blobs:
        blob_off[(t, k, lang)] = off
        off += len(tree[t][k][lang]) + (-len(tree[t][k][lang]) % 4)

    out = bytearray(off)

    def directory(at, entries):
        """Entries are (name field, target). The high bit marks a name string or a subdirectory."""
        named = sum(1 for name, _ in entries if name & 0x80000000)
        struct.pack_into("<IIHHHH", out, at, 0, 0, 0, 0, named, len(entries) - named)
        for i, (name, target) in enumerate(entries):
            struct.pack_into("<II", out, at + 16 + 8 * i, name, target)

    directory(0, [(t, 0x80000000 | type_off[t]) for t in types])
    for t in types:
        directory(type_off[t], [((0x80000000 | name_off[(t, k)]) if isinstance(k, str) else k,
                                 0x80000000 | lang_off[(t, k)]) for k in ordered(tree[t])])
    for t, k in keys:
        directory(lang_off[(t, k)], [(lang, entry_off[(t, k, lang)]) for lang in sorted(tree[t][k])])
        for lang, blob in tree[t][k].items():
            at = (t, k, lang)
            struct.pack_into("<IIII", out, entry_off[at], RSRC_RVA + blob_off[at], len(blob), 0, 0)
            out[blob_off[at]:blob_off[at] + len(blob)] = blob
        if isinstance(k, str):
            raw = struct.pack("<H", len(k)) + k.encode("utf-16-le")
            out[name_off[(t, k)]:name_off[(t, k)] + len(raw)] = raw
    return bytes(out)


def relocations(rvas):
    out = bytearray()
    pages = {}
    for rva in sorted(rvas):
        pages.setdefault(rva & ~0xFFF, []).append(rva & 0xFFF)
    for page, offsets in sorted(pages.items()):
        entries = [(3 << 12) | o for o in offsets]
        if len(entries) % 2:
            entries.append(0)
        out += struct.pack("<II", page, 8 + 2 * len(entries)) + struct.pack(f"<{len(entries)}H", *entries)
    return bytes(out)


DOS_MESSAGE = b"This program cannot be run in DOS mode.\r\r\n$"


def write_pe(path, sections, dirs, dll):
    """Write a PE32 file from [(name, rva, bytes, characteristics[, size in memory])] and
    {directory index: (rva, size)}. A section without bytes, such as BSS, has none in the file."""
    file_align, sect_align, headers = 0x200, 0x1000, 0x400
    raw_off, table = headers, []
    for name, rva, body, chars, *vsize in sections:
        raw_size = len(body) + (-len(body) % file_align)
        table.append((name, rva, body, chars, raw_off if body else 0, raw_size, vsize[0] if vsize else len(body)))
        raw_off += raw_size
    end = max(rva + vsize for _, rva, _, _, _, _, vsize in table)
    size_of_image = end + (-end % sect_align)
    data_dirs = b"".join(struct.pack("<II", *dirs.get(i, (0, 0))) for i in range(16))
    optional = struct.pack(
        "<HBBIIIIIIIIIHHHHHHIIIIHHIIIIII",
        0x10B, 2, 25, len(sections[0][2]), 0, 0, TEXT_RVA, TEXT_RVA, DATA_RVA, IMAGE_BASE,
        sect_align, file_align, 4, 0, 0, 0, 4, 0, 0, size_of_image, headers, 0, 2, 0,
        0x100000, 0x4000, 0x100000, 0x1000, 0, 16) + data_dirs
    coff = struct.pack("<HHIIIHH", 0x14C, len(sections), 0, 0, 0, len(optional),
                       0x2102 if dll else 0x0102)
    header = bytearray(headers)
    header[0:2] = b"MZ"
    header[0x4E:0x4E + len(DOS_MESSAGE)] = DOS_MESSAGE
    struct.pack_into("<I", header, 0x3C, 0x80)
    pos = 0x80
    for chunk in (b"PE\0\0", coff, optional):
        header[pos:pos + len(chunk)] = chunk
        pos += len(chunk)
    for name, rva, body, chars, off, raw_size, vsize in table:
        header[pos:pos + 40] = struct.pack("<8sIIIIIIHHI", name, vsize, rva, raw_size, off,
                                           0, 0, 0, 0, chars)
        pos += 40
    with open(path, "wb") as fh:
        fh.write(header)
        for _name, _rva, body, _chars, _off, raw_size, _vsize in table:
            fh.write(body + b"\0" * (raw_size - len(body)))


def build(path, with_exports, with_relocs, slot_count=19, helper_parent=0, strings=None):
    """Write a fixture and return the addresses the tests check.

    helper_parent goes into THelper's vmtParent slot, and strings, when
    given, replaces the string table block as {language: bytes}.
    """
    data = Section(DATA_RVA)
    module_var = data.u32(0)
    literal = ansi_literal(data, LITERAL.encode("cp1252"))
    bad_literal = ansi_literal(data, BAD_LITERAL)
    data.align()
    data.ptr(bad_literal)
    data.align()
    record = data.ptr(module_var)
    data.u32(FIRST_STRING_ID)
    unused_record = data.ptr(module_var)
    data.u32(FIRST_STRING_ID + 1)
    import_dir = imports(data, "vcl70.bpl", ["@Forms@TForm@", "@Stdctrls@TButton@",
                                             "@Dialogs@ShowMessage$qqrx17System@AnsiString"])
    slots = import_dir[2]
    helper, helper_cell = vmt(data, "THelper", helper_parent, slot_count=slot_count)
    base, base_cell = vmt(data, "TFBaseEdit", slots["@Forms@TForm@"], methods=[("FormShow", VA_SHOW)],
                          slot_count=slot_count)
    edit, _ = vmt(data, "TFOrderEdit", base_cell,
                  methods=[("BtnSaveClick", VA_SAVE), ("BtnCancelClick", VA_CANCEL)],
                  fields=[(0x3A4, 0, "BtnSave"), (0x3A8, 1, "Helper")],
                  field_types=[slots["@Stdctrls@TButton@"], helper_cell], slot_count=slot_count)
    dirs = {1: import_dir[:2]}
    if with_exports:
        # BtnCancelClick stays unexported so the BPL resolves it through the VMT.
        dirs[0] = exports(data, "orders.bpl", {
            "@Uorders@TOrder@Post$qqrv": VA_POST,
            "@Uorders@TFOrderEdit@BtnSaveClick$qqrp14System@TObject": VA_SAVE,
            "@Uorders@TFBaseEdit@FormShow$qqrp14System@TObject": VA_SHOW,
            "@Uorders@SInvalidOrder": record,
            "@Uorders@TFOrderEdit@": edit,
        })

    text = Section(TEXT_RVA)
    text.pad_to(F_POST)
    text.put(b"\x55\x8b\xec\xba")
    text.ptr(literal)
    text.put(b"\xb8")
    text.ptr(record)
    text.put(b"\xe8" + struct.pack("<i", THUNK - (F_POST + 18)))
    text.put(b"\x5d\xc3")
    for off in (F_SAVE, F_SHOW, F_CANCEL):
        text.pad_to(off)
        text.put(b"\x55\x8b\xec\x5d\xc3")
    text.pad_to(THUNK)
    text.put(b"\xff\x25")
    text.ptr(slots["@Dialogs@ShowMessage$qqrx17System@AnsiString"])

    form = b"TPF0" + dfm_object("TFOrderEdit", "FOrderEdit", [
        dfm_int("Left", 8),
        dfm_int("Width", 320),
        dfm_string("Caption", CAPTION),
        dfm_ident("OnShow", "FormShow"),
        dfm_ident("OnClose", "FormClose"),
        dfm_collection("Columns", [[dfm_string("Title", "Customer"), dfm_int("Width", 50)]]),
    ], [
        dfm_object("TButton", "BtnSave", [dfm_int("Top", 200), dfm_ident("OnClick", "BtnSaveClick")]),
        dfm_object("TButton", "BtnCancel", [dfm_ident("OnClick", "BtnCancelClick")]),
    ])
    ghost = b"TPF0" + dfm_object("TFGhost", "FGhost", [dfm_ident("OnClick", "GhostClick")])
    rsrc = resources({
        RT_STRING: {4096: strings or string_block(["Invalid order %s", "Order saved"])},
        RT_RCDATA: {"TFORDEREDIT": form, "TFGHOST": ghost},
    })
    dirs[2] = (RSRC_RVA, len(rsrc))

    sections = [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                (b".rsrc", RSRC_RVA, rsrc, 0x40000040)]
    if with_relocs:
        reloc = relocations(text.relocs + data.relocs)
        sections.append((b".reloc", RELOC_RVA, reloc, 0x42000040))
        dirs[5] = (RELOC_RVA, len(reloc))
    write_pe(path, sections, dirs, dll=with_exports)
    return {"literal": literal, "record": record, "unused_record": unused_record,
            "helper": helper, "base": base, "edit": edit}


# Sequences that a terminal acts on, in the bytes of a short string, where 0x9D and
# 0x90 are C1 controls, and in the text of a UTF-8 or UTF-16 string or of a name of
# a resource, which can have any character. A line break followed by the start of a
# line of the output would fake one.
TERMINAL = "\x1b[2J\x1b]0;t\x07\r\nobject\x08\x7f\x9d\x90"
TERMINAL_WIDE = "\x1b[31m\x9b\x85\u061c\u202e\u2066\u2028\u2029\r\nend\x08\x7f\x07"
# Bytes that are C1 controls in Latin-1. cp1252, which reads the short strings,
# leaves some of them as controls and turns the others into punctuation.
C1 = "\x9b\x85"
ANSI = "\x81\x8d\x8f\x9b\x85"
QUOTED_ANSI = "#129#141#143'\u203a\u2026'"
# The same as safe() and as dfm_quote() write them.
SAFE = r"\x1b[2J\x1b]0;t\x07\x0d\x0aobject\x08\x7f\x9d\x90"
SAFE_WIDE = r"\x1b[31m\x9b\x85\x61c\x202e\x2066\x2028\x2029\x0d\x0aend\x08\x7f\x07"
QUOTED = "#27'[2J'#27']0;t'#7#13#10'object'#8#127#157#144"
QUOTED_WIDE = "#27'[31m'#155#133#1564#8238#8294#8232#8233#13#10'end'#8#127#7"
# A method name of an ident and of a published method, so both are read alike.
METHOD = "Do\x1b[2J\r\n    0x00000000 Fake\x08\x7f"
SAFE_METHOD = r"Do\x1b[2J\x0d\x0a    0x00000000 Fake\x08\x7f"


def latin_short(text):
    """A short string with any byte, unlike short_string, which encodes in cp1252."""
    raw = text.encode("latin-1")
    return bytes([len(raw)]) + raw


def sized(raw, count=None):
    """The body of a value that starts with its 32-bit length."""
    return struct.pack("<i", len(raw) if count is None else count) + raw


def build_forms(path, forms):
    """Write a package that holds only the given form resources."""
    text = Section(TEXT_RVA)
    text.put(b"\x55\x8b\xec\x5d\xc3")
    data = Section(DATA_RVA)
    data.u32(0)
    rsrc = resources({RT_RCDATA: forms})
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                    (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".rsrc", RSRC_RVA, rsrc, 0x40000040)], {2: (RSRC_RVA, len(rsrc))}, dll=True)


def build_hostile_forms(path):
    """Write a package whose forms, resource names, published methods and imports
    carry terminal sequences wherever `dfm` reads them, and return the address of
    the method and the size of each form."""
    short = latin_short

    def prop(name, kind, body=b""):
        return short(name) + bytes([kind]) + body

    def component(cls, name, props=(), children=(), flags=None, position=b""):
        prefix = b"" if flags is None else bytes([0xF0 | flags]) + position
        return prefix + short(cls) + short(name) + b"".join(props) + b"\0" + b"".join(children) + b"\0"

    text = Section(TEXT_RVA)
    method = text.put(b"\x55\x8b\xec\x5d\xc3")
    data = Section(DATA_RVA)
    data.u32(0)
    parent = "@Forms@TForm" + TERMINAL + C1 + "@"
    hints = []
    for name in (parent,):
        data.align(2)
        hints.append(data.va - IMAGE_BASE)
        data.put(b"\0\0" + name.encode("latin-1") + b"\0")
    dll = data.put(("vcl" + TERMINAL + C1 + ".bpl").encode("latin-1") + b"\0") - IMAGE_BASE
    data.align()
    lookup = data.va - IMAGE_BASE
    data.u32(hints[0])
    data.u32(0)
    iat = data.va
    data.u32(hints[0])
    data.u32(0)
    descriptor = data.va - IMAGE_BASE
    data.put(struct.pack("<5I", lookup, 0, 0, dll, iat - IMAGE_BASE))
    data.put(b"\0" * 20)
    _base, base_cell = vmt(data, "TBase", iat, methods=[(METHOD, method)])
    vmt(data, "TOwner", base_cell)

    collection = b"\x01" + prop("Cap" + TERMINAL, 6, short(TERMINAL)) + prop("On" + TERMINAL, 7, short(METHOD)) + b"\0"
    wide = TERMINAL_WIDE.encode("utf-16-le")
    main = b"TPF0" + component("TOwner", TERMINAL, [
        prop("P" + TERMINAL, 7, short(TERMINAL)),
        prop("Short", 6, short(TERMINAL)),
        prop("Ansi", 6, short(ANSI)),
        # Numbers that have no plain form in every output.
        prop("NaN", 17, struct.pack("<d", float("nan"))),
        prop("Inf", 17, struct.pack("<d", float("-inf"))),
        prop("Big", 19, struct.pack("<q", -(1 << 63))),
        prop("Long", 12, sized(TERMINAL.encode("latin-1"))),
        prop("Utf8", 20, sized(TERMINAL_WIDE.encode("utf-8"))),
        prop("Wide", 18, sized(wide, len(wide) // 2)),
        prop("Set", 11, short(TERMINAL) + b"\0"),
        prop("List", 1, b"\x06" + short(TERMINAL) + b"\x07" + short(TERMINAL) + b"\0"),
        prop("Items", 14, collection + b"\0"),
        prop("Data", 10, sized(TERMINAL.encode("latin-1"))),
        prop("OnShow", 7, short(METHOD)),
        prop("OnClose", 7, short("Gone" + TERMINAL)),
    ], [
        # An inline frame owns the events of its components, here with no VMT.
        component(TERMINAL, TERMINAL, [prop("OnClick", 7, short(TERMINAL))], flags=4),
    ])
    # A position among the siblings that is a text.
    position = b"TPF0" + component("TOwner", "A", flags=2, position=b"\x06" + short(TERMINAL))
    root = b"TPF0" + component(TERMINAL, "C")
    forms = {"A" + TERMINAL_WIDE: main, "B" + TERMINAL_WIDE: position, "C" + TERMINAL_WIDE: root}
    rsrc = resources({RT_RCDATA: forms})
    reloc = relocations(data.relocs)
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                    (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".rsrc", RSRC_RVA, rsrc, 0x40000040),
                    (b".reloc", RELOC_RVA, reloc, 0x42000040)],
             {1: (descriptor, 40), 2: (RSRC_RVA, len(rsrc)), 5: (RELOC_RVA, len(reloc))}, dll=True)
    return method, [len(main), len(position), len(root)]


WIDGET_GUID = bytes(range(0x30, 0x40))


def build_vcall(path, regression=False, unknown=False, recursive_nested=None, array_layout=None, foreign_write=None,
                nested_chain=None, interface_field=False):
    """Write a fixture with four indirect calls in TKennel.Feed and return their addresses.

    TDog descends from TAnimal and TCar from nothing, each with one virtual
    method in slot 0. TKennel has a published field Pet of type TAnimal at
    0x40. Feed calls slot 0 on a TDog the constructor creates, on Pet, on the
    result of Pick (a plain function, so the type is unknown) and on that
    result after handing it to the static method TDog.Bark. Choose creates a
    TDog or a TCar depending on a branch, Guarded hands the result of Pick to
    TDog.Bark only inside an `if`, and Join calls slot 0 on Pet or on the
    result of Pick, depending on the path. UseGlobal calls slot 0 on the
    imported variable Kennel, which BarkGlobal hands to TDog.Bark directly.
    GetDog returns what the TDog constructor gives back, and UseGetDog calls
    slot 0 on its result. TKennel.SetPet stores its const TDog parameter in the
    unpublished field +0x44, TCar.Park stores a TCar at the same offset of a
    TCar, and TKennel.UsePet calls slot 0 on the field. CallHelper hands a new
    TDog to an unnamed function that calls slot 0 on its eax, and Pointed is the
    same function with its address in a data table. Outer calls slot 0 on a local
    a nested procedure fills with a TDog. UseShop calls slot 0 on what the
    virtual method of TShop returns, a TDog. TKennel.SetSlot stores a TDog in an
    array of records at +0x184 and TKennel.UseSlot calls slot 0 on an element.
    With nested_chain, the nested procedure of Outer hands the frame on to a sibling that writes
    a TCar into the local ("sibling") or only reads it ("sibling-read"), or its own frame to a
    procedure nested in it that reaches the local two links up ("grandchild"). With "stack-link" it
    takes a stack parameter, so its link sits above it, and with "escape" it stores the frame in a
    global. With "returned", it leaves the frame in eax and Outer writes a TCar through it. With
    "loop", Outer calls a nested procedure that only reads the local twice in a loop. With
    "handler", it calls one inside a try block and once more after it, where an exception handler
    can also lead.
    With interface_field, THolder.SetUp stores a new TWidget turned into its IWidget (add edx, 0x10)
    in the unpublished field +0x50 through add eax, 0x50 and IntfCopy, FillRecord stores a value of
    unknown type at +0x50 of a record on its stack, and THolder.Use calls slot 0 on the field.
    """
    data = Section(DATA_RVA)
    text = Section(TEXT_RVA)
    text.pad_to(0x10)
    funcs = {}
    for name in ("SpeakA", "SpeakD", "DriveC", "DogCreate", "CarCreate", "Pick", "Bark"):
        text.align(16, b"\xcc")
        funcs[name] = text.put(b"\x55\x8b\xec")
        if name == "Pick" and regression and unknown:
            text.put(b"\xa1")                                # Load an object reference of unknown class.
            text.ptr(data.u32(0))
        text.put(b"\x5d\xc3")
    animal, animal_cell = vmt(data, "TAnimal", virtuals=[funcs["SpeakA"]])
    dog, dog_cell = vmt(data, "TDog", animal_cell, virtuals=[funcs["SpeakD"]])
    _, car_cell = vmt(data, "TCar", virtuals=[funcs["DriveC"]])

    def call(target):
        text.put(b"\xe8" + struct.pack("<i", target - (text.va + 5)))

    def make_other_object():
        if unknown:
            call(funcs["Pick"])
        else:
            text.put(b"\xb2\x01\xa1")
            text.ptr(car_cell)
            call(funcs["CarCreate"])

    text.align(16, b"\xcc")
    shop_get = text.put(b"\x55\x8b\xec")
    if regression:
        text.put(b"\x85\xc9\x74\x0e")                         # test ecx, ecx; jz to the second return path
    text.put(b"\xb2\x01\xa1")                                 # TShop.GetDog returns a new TDog in eax
    text.ptr(dog_cell)
    call(funcs["DogCreate"])
    text.put(b"\x5d\xc3")
    if regression:
        make_other_object()
        text.put(b"\xc9\xc3")                                 # leave; ret
    vmt(data, "TShop", virtuals=[shop_get])
    # The array at +0x184 is declared in TKennel, so it ends inside TKennel's instance. With
    # "unknown-size", TKennel has no size and the array can't be bounded.
    kennel_size = (0 if array_layout == "unknown-size" else 0x18f) if array_layout else 0x3b0
    _, kennel_cell = vmt(data, "TKennel", fields=[(0x40, 0, "Pet")], field_types=[animal_cell], size=kennel_size)
    if array_layout in ("descendant", "unknown-size"):
        vmt(data, "TLargeKennel", kennel_cell, size=0x190)

    text.align(16, b"\xcc")
    feed = text.put(b"\x55\x8b\xec\x53\x56\x8b\xd8")    # push ebp; mov ebp, esp; push ebx; push esi; mov ebx, eax
    text.put(b"\xb2\x01\xa1")                              # mov dl, 1; mov eax, [TDog cell]
    text.ptr(dog_cell)
    call(funcs["DogCreate"])
    text.put(b"\x8b\x10")                                  # mov edx, [eax]
    site_ctor = text.put(b"\xff\x12")                       # call dword [edx]
    text.put(b"\x8b\x43\x40\x8b\x10")                      # mov eax, [ebx + 0x40]; mov edx, [eax]
    site_field = text.put(b"\xff\x12")
    call(funcs["Pick"])
    text.put(b"\x8b\x10")
    site_unknown = text.put(b"\xff\x12")
    call(funcs["Pick"])
    text.put(b"\x8b\xf0\x8b\xc6")                          # mov esi, eax; mov eax, esi
    call(funcs["Bark"])
    text.put(b"\x8b\xc6\x8b\x10")                          # mov eax, esi; mov edx, [eax]
    site_self = text.put(b"\xff\x12")
    not_indirect = text.put(b"\x5e\x5b\x5d\xc3")           # pop esi; pop ebx; pop ebp; ret

    prologue = b"\x55\x8b\xec\x53\x56\x8b\xd8"
    epilogue = b"\x5e\x5b\x5d\xc3"
    text.align(16, b"\xcc")
    choose = text.put(prologue + b"\x85\xd2\x74\x0e\xb2\x01\xa1")  # test edx, edx; jz (car); mov dl, 1; mov eax, [TDog]
    text.ptr(dog_cell)
    call(funcs["DogCreate"])
    text.put(b"\xeb\x0c\xb2\x01\xa1")                      # jmp (join); (car) mov dl, 1; mov eax, [TCar]
    text.ptr(car_cell)
    call(funcs["CarCreate"])
    text.put(b"\x8b\x10")                                  # (join) mov edx, [eax]
    site_choose = text.put(b"\xff\x12")
    text.put(epilogue)

    text.align(16, b"\xcc")
    guarded = text.put(prologue)
    call(funcs["Pick"])
    text.put(b"\x8b\xf0\x85\xdb\x74\x07\x8b\xc6")          # mov esi, eax; test ebx, ebx; jz (skip); mov eax, esi
    call(funcs["Bark"])
    text.put(b"\x8b\xc6\x8b\x10")                          # (skip) mov eax, esi; mov edx, [eax]
    site_guarded = text.put(b"\xff\x12")
    text.put(epilogue)

    text.align(16, b"\xcc")
    join = text.put(prologue)
    call(funcs["Pick"])
    text.put(b"\x85\xd2\x74\x03\x8b\x43\x40\x8b\x10")      # test edx, edx; jz (l); mov eax, [ebx + 0x40]; (l) mov edx, [eax]
    site_join = text.put(b"\xff\x12")
    text.put(epilogue)

    text.align(16, b"\xcc")
    get_dog = text.put(b"\x55\x8b\xec\xb2\x01\xa1")      # push ebp; mov ebp, esp; mov dl, 1; mov eax, [TDog cell]
    text.ptr(dog_cell)
    call(funcs["DogCreate"])
    text.put(b"\x5d\xc3")                                  # pop ebp; ret
    text.align(16, b"\xcc")
    use_get_dog = text.put(prologue)
    call(get_dog)
    text.put(b"\x8b\x10")
    site_returned = text.put(b"\xff\x12")
    text.put(epilogue)
    text.align(16, b"\xcc")
    set_pet = text.put(b"\x55\x8b\xec\x89\x50\x44\x5d\xc3")  # mov [eax + 0x44], edx
    text.align(16, b"\xcc")
    park = text.put(b"\x55\x8b\xec\x89\x50\x44\x5d\xc3")
    text.align(16, b"\xcc")
    use_pet = text.put(prologue + b"\x8b\x43\x44\x8b\x10")    # mov eax, [ebx + 0x44]; mov edx, [eax]
    site_written = text.put(b"\xff\x12")
    text.put(epilogue)

    def helper_body():
        return text.put(b"\x55\x8b\xec\x8b\x10")             # push ebp; mov ebp, esp; mov edx, [eax]

    text.align(16, b"\xcc")
    helper = helper_body()
    site_callers = text.put(b"\xff\x12")
    text.put(b"\x5d\xc3")
    text.align(16, b"\xcc")
    if regression:
        short_wrapper = text.put(b"\x55\x8b\xec")
        make_other_object()
        text.put(b"\x5d\xeb" + struct.pack("<b", helper - (text.va + 3)))  # pop ebp; jmp short helper
        text.align(16, b"\xcc")
    pointed = helper_body()
    site_pointed = text.put(b"\xff\x12")
    text.put(b"\x5d\xc3")
    data.align()
    data.ptr(pointed)                                         # the address of Pointed is taken
    text.align(16, b"\xcc")
    call_helper = text.put(b"\x55\x8b\xec\xb2\x01\xa1")     # mov dl, 1; mov eax, [TDog cell]
    text.ptr(dog_cell)
    call(funcs["DogCreate"])
    call(helper)
    call(funcs["DogCreate"])
    call(pointed)
    text.put(b"\x5d\xc3")

    text.align(16, b"\xcc")
    helper_nested = None
    if nested_chain in ("sibling", "sibling-read", "grandchild"):
        helper_nested = text.put(b"\x55\x8b\xec")
        if nested_chain == "sibling-read":
            text.put(b"\x8b\x45\x08\x8b\x50\xfc")             # mov eax, [ebp + 8]; mov edx, [eax - 4]
        else:
            make_other_object()
            text.put(b"\x8b\x55\x08")                         # mov edx, [ebp + 8]
            if nested_chain == "grandchild":
                text.put(b"\x8b\x52\x08")                     # mov edx, [edx + 8], the link of the frame above
            text.put(b"\x89\x42\xfc")                         # mov [edx - 4], eax
        text.put(b"\x5d\xc3")
        text.align(16, b"\xcc")
    nested = text.put(b"\x55\x8b\xec")
    if nested_chain:
        if helper_nested:
            # The sibling gets the link this procedure got, and the grandchild gets this frame.
            text.put(b"\x55" if nested_chain == "grandchild" else b"\xff\x75\x08")
            call(helper_nested)
            text.put(b"\x59")
        elif nested_chain == "stack-link":
            make_other_object()
            text.put(b"\x8b\x55\x0c\x89\x42\xfc")             # mov edx, [ebp + 0xc]; mov [edx - 4], eax
        elif nested_chain in ("loop", "handler"):
            text.put(b"\x8b\x45\x08\x8b\x50\xfc")             # mov eax, [ebp + 8]; mov edx, [eax - 4]
        elif nested_chain == "returned":
            text.put(b"\x8b\x45\x08")                         # mov eax, [ebp + 8], left as the result
        elif nested_chain == "escape":
            text.put(b"\x8b\x45\x08\xa3")                     # mov eax, [ebp + 8]; mov [global], eax
            text.ptr(data.u32(0))
        text.put(b"\x5d" + (b"\xc2\x04\x00" if nested_chain == "stack-link" else b"\xc3"))
    elif recursive_nested:
        text.put(b"\x85\xc0\x74")                          # test eax, eax; jz to the epilogue
        branch = len(text.buf)
        text.put(b"\x00")
        if recursive_nested == "write":
            make_other_object()
            text.put(b"\x8b\x55\x08\x89\x42\xfc")          # mov edx, [ebp + 8]; mov [edx - 4], eax
        text.put(b"\x8b\x45\x08\x8b\x50\xfc")              # mov eax, [ebp + 8]; mov edx, [eax - 4]
        text.put(b"\xff\x75\x08" if recursive_nested == "stack" else b"\x50")
        text.put(b"\x31\xc0")                              # zero eax for the recursive base case
        call(nested)
        text.put(b"\x59")                                  # pop ecx to discard the stack argument
        if recursive_nested == "escape":
            text.put(b"\x51")                              # push the popped frame to a different routine
            call(funcs["Pick"])
            text.put(b"\x59")
        text.buf[branch] = len(text.buf) - branch - 1
    else:
        text.put(b"\xb2\x01\xa1")                          # Create a TDog in the nested procedure.
        text.ptr(dog_cell)
        call(funcs["DogCreate"])
        text.put(b"\x8b\x55\x08\x89\x42\xfc")              # mov edx, [ebp + 8]; mov [edx - 4], eax
        if regression:
            make_other_object()
            # The write through ecx overwrites the same parent local.
            text.put(b"\x8b\x55\x08\x8d\x4a\xf8\x89\x41\x04")  # lea ecx, [edx - 8]; mov [ecx + 4], eax
    text.put(b"\x5d\xc3")
    text.align(16, b"\xcc")
    outer = text.put(b"\x55\x8b\xec\x51")                    # Reserve the parent local with push ecx.
    if recursive_nested or nested_chain:
        text.put(b"\xb2\x01\xa1")
        text.ptr(dog_cell)
        call(funcs["DogCreate"])
    else:
        text.put(b"\x33\xc0")
    if nested_chain == "handler":
        text.put(b"\x89\x45\xfc\x31\xc0\x55\x68")               # mov [ebp - 4], eax; xor eax, eax; push ebp; push handler
        handler_at = len(text.buf)
        text.ptr(0xFFFFFFFF)
        text.put(b"\x64\xff\x30\x64\x89\x20\x55")               # push fs:[eax]; mov fs:[eax], esp; push ebp
        call(nested)
        text.put(b"\x59\x31\xc0\x5a\x59\x59\x64\x89\x10\xeb\x02")  # pop ecx; close the frame; jmp past the handler
        struct.pack_into("<I", text.buf, handler_at, text.va)
        text.put(b"\xeb\x00\x55")                              # the handler jumps on; push ebp
        call(nested)
        text.put(b"\x59\x55")                                  # pop ecx; push ebp, for the pop below
    elif nested_chain == "loop":
        text.put(b"\x89\x45\xfc\xbe\x02\x00\x00\x00")          # mov [ebp - 4], eax; mov esi, 2
        loop = text.va
        text.put(b"\x55")                                      # push ebp
        call(nested)
        text.put(b"\x59\x4e\x75" + bytes([(loop - (text.va + 3)) & 0xFF]))  # pop ecx; dec esi; jnz loop
        text.put(b"\x55")                                      # push ebp, for the pop below
    else:
        text.put(b"\x89\x45\xfc\x55")                        # mov [ebp - 4], eax; push ebp
        if nested_chain == "stack-link":
            text.put(b"\x6a\x00")                              # push 0, the stack parameter
        call(nested)
    if nested_chain == "returned":
        text.put(b"\x59\x8b\xd0")                              # pop ecx; mov edx, eax
        make_other_object()
        text.put(b"\x89\x42\xfc\x55")                          # mov [edx - 4], eax; push ebp, for the pop below
    
    text.put(b"\x59\x8b\x45\xfc\x8b\x10")                   # pop ecx; mov eax, [ebp - 4]; mov edx, [eax]
    site_nested = text.put(b"\xff\x12")
    text.put(b"\x59\x5d\xc3")                               # pop ecx; pop ebp; ret

    text.align(16, b"\xcc")
    use_shop = text.put(b"\x55\x8b\xec\x8b\x10\xff\x12")     # mov edx, [eax]; call [edx] (TShop.GetDog)
    text.put(b"\x8b\x10")
    site_virtual = text.put(b"\xff\x12")
    text.put(b"\x5d\xc3")

    # An unnamed function right after the literals of the previous one, with no padding to show the
    # boundary, that only a direct call reaches.
    text.align(16, b"\xcc")
    text.put(b"\x03CPR")
    after_literal = text.put(b"\x55\x8b\xec\x8b\x10")      # mov edx, [eax]
    site_after_literal = text.put(b"\xff\x12")
    text.put(b"\x5d\xc3")
    text.align(16, b"\xcc")
    text.put(b"\x55\x8b\xec")
    call(after_literal)
    text.put(b"\x5d\xc3")

    text.align(16, b"\xcc")
    set_slot = text.put(b"\x55\x8b\xec\x89\x94\xc8" + struct.pack("<i", 0x184) + b"\x5d\xc3")  # mov [eax + ecx*8 + 0x184], edx
    text.align(16, b"\xcc")
    if regression or array_layout:
        set_second_slot = text.put(prologue)
        make_other_object()
        text.put(b"\x89\x83" + struct.pack("<i", 0x18c) + epilogue)  # mov [ebx + 0x18c], eax
        text.align(16, b"\xcc")
    if foreign_write:
        # Foreign writes element 1 through an object of unknown class (what Pick returns), a new
        # TCar, or a bit mask, which can't be a reference.
        foreign = text.put(prologue)
        call(funcs["Pick"])
        text.put(b"\x8b\xd8")                                   # mov ebx, eax
        if foreign_write == "object":
            text.put(b"\xb2\x01\xa1")
            text.ptr(car_cell)
            call(funcs["CarCreate"])
        else:
            text.put(b"\xb8\x01\x00\x00\x00\xd3\xe0")           # mov eax, 1; shl eax, cl
        text.put(b"\x89\x83" + struct.pack("<i", 0x18c) + epilogue)  # mov [ebx + 0x18c], eax
        text.align(16, b"\xcc")
    use_slot = text.put(prologue + b"\x8b\x84\xcb" + struct.pack("<i", 0x184) + b"\x8b\x10")  # mov eax, [ebx + ecx*8 + 0x184]
    site_element = text.put(b"\xff\x12")
    text.put(epilogue)

    imported = ["@Ucore@Kennel", "@Ucore@Kennels$qqrv"] + (["@System@@IntfCopy$qqrv"] if interface_field else [])
    imp_rva, imp_size, slots = imports(data, "core.bpl", imported)
    holder_names, holder_sites = {}, {}
    if interface_field:
        data.align()
        data.put(b"\x0f" + short_string("IWidget") + struct.pack("<I", 0) + b"\x00" + WIDGET_GUID)
        text.align(16, b"\xcc")
        widget_ping = text.put(b"\x55\x8b\xec\x5d\xc3")
        text.align(16, b"\xcc")
        widget_create = text.put(b"\x55\x8b\xec\x5d\xc3")
        text.align(16, b"\xcc")
        stub = text.put(b"\x83\xc0\xf0")                           # add eax, -0x10
        text.put(b"\xe9" + struct.pack("<i", widget_ping - (text.va + 5)))
        data.align()
        vtable = data.ptr(stub)
        table = data.u32(1)
        data.put(WIDGET_GUID)
        data.ptr(vtable)
        data.u32(0x10)
        data.u32(0)
        _, widget_cell = vmt(data, "TWidget", intf_table=table, size=0x20)
        vmt(data, "THolder", size=0x60)
        text.align(16, b"\xcc")
        set_up = text.put(b"\x55\x8b\xec\x53\x8b\xd8\xb2\x01\xa1")   # push ebx; mov ebx, eax; mov dl, 1; mov eax, [cell]
        text.ptr(widget_cell)
        call(widget_create)
        text.put(b"\x8b\xd0\x85\xd2\x74\x03\x83\xc2\x10")           # mov edx, eax; test edx, edx; je; add edx, 0x10
        text.put(b"\x8b\xc3\x83\xc0\x50\xff\x15")                   # mov eax, ebx; add eax, 0x50; call [IntfCopy]
        text.ptr(slots["@System@@IntfCopy$qqrv"])
        text.put(b"\x5b\x5d\xc3")
        text.align(16, b"\xcc")
        use_holder = text.put(b"\x55\x8b\xec\x8b\x40\x50\x8b\x10")   # mov eax, [eax + 0x50]; mov edx, [eax]
        holder_sites["holder"] = text.put(b"\xff\x12")
        text.put(b"\x5d\xc3")
        text.align(16, b"\xcc")
        fill_record = text.put(b"\x55\x8b\xec\x81\xec\x00\x01\x00\x00\x56\x8d\xb5\x00\xff\xff\xff")
        call(funcs["Pick"])
        text.put(b"\x89\x46\x50\x5e\x8b\xe5\x5d\xc3")              # mov [esi + 0x50], eax
        holder_sites["widget_ping"] = widget_ping
        holder_names = {"@Ukennel@TWidget@$bctr$qqrv": widget_create, "@Ukennel@TWidget@Ping$qqrv": widget_ping,
                        "@Ukennel@THolder@SetUp$qqrv": set_up, "@Ukennel@THolder@Use$qqrv": use_holder,
                        "@Ukennel@FillRecord$qqrv": fill_record}
    text.align(16, b"\xcc")
    bark_global = text.put(prologue + b"\xa1")                # mov eax, [Kennel slot]
    text.ptr(slots["@Ucore@Kennel"])
    text.put(b"\x8b\x00")                                  # mov eax, [eax]
    call(funcs["Bark"])
    text.put(epilogue)
    text.align(16, b"\xcc")
    use_global = text.put(prologue + b"\xa1")
    text.ptr(slots["@Ucore@Kennel"])
    text.put(b"\x8b\x00\x8b\x10")                          # mov eax, [eax]; mov edx, [eax]
    site_global = text.put(b"\xff\x12")
    text.put(epilogue)
    text.align(16, b"\xcc")
    use_function = text.put(prologue + b"\xa1")             # the same load from the slot of a function
    text.ptr(slots["@Ucore@Kennels$qqrv"])
    text.put(b"\x8b\x00\x8b\x10")
    site_function = text.put(b"\xff\x12")
    text.put(epilogue)

    names = {
        "@Ukennel@TAnimal@Speak$qqrv": funcs["SpeakA"],
        "@Ukennel@TDog@Speak$qqrv": funcs["SpeakD"],
        "@Ukennel@TCar@Drive$qqrv": funcs["DriveC"],
        "@Ukennel@TDog@$bctr$qqrv": funcs["DogCreate"],
        "@Ukennel@TCar@$bctr$qqrv": funcs["CarCreate"],
        "@Ukennel@TKennel@Choose$qqro": choose,
        "@Ukennel@TKennel@Guarded$qqrv": guarded,
        "@Ukennel@TKennel@Join$qqro": join,
        "@Ukennel@Pick$qqrv": funcs["Pick"],
        "@Ukennel@TDog@Bark$qqrv": funcs["Bark"],
        **holder_names,
        "@Ukennel@TKennel@Feed$qqrv": feed,
        "@Ukennel@BarkGlobal$qqrv": bark_global,
        "@Ukennel@UseGlobal$qqrv": use_global,
        "@Ukennel@UseFunction$qqrv": use_function,
        "@Ukennel@GetDog$qqrv": get_dog,
        "@Ukennel@UseGetDog$qqrv": use_get_dog,
        "@Ukennel@TKennel@SetPet$qqrpx12Ukennel@TDog": set_pet,
        "@Ukennel@TCar@Park$qqrpx12Ukennel@TCar": park,
        "@Ukennel@TKennel@UsePet$qqrv": use_pet,
        "@Ukennel@CallHelper$qqrv": call_helper,
        "@Ukennel@Outer$qqrv": outer,
        "@Ukennel@UseShop$qqrp13Ukennel@TShop": use_shop,
        "@Ukennel@TShop@GetDog$qqrv": shop_get,
        "@Ukennel@TKennel@SetSlot$qqrpx12Ukennel@TDogi": set_slot,
        "@Ukennel@TKennel@UseSlot$qqrv": use_slot,
    }
    if regression:
        names["@Ukennel@ShortWrapper$qqrv"] = short_wrapper
    if foreign_write:
        names["@Ukennel@Foreign$qqrv"] = foreign
    if regression or array_layout:
        owner = "TLargeKennel" if array_layout in ("descendant", "unknown-size") else "TKennel"
        names[f"@Ukennel@{owner}@SetSecondSlot$qqrv"] = set_second_slot
    dirs = {0: exports(data, "kennel.bpl", names), 1: (imp_rva, imp_size)}
    reloc = relocations(text.relocs + data.relocs)
    dirs[5] = (RELOC_RVA, len(reloc))
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                    (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".reloc", RELOC_RVA, reloc, 0x42000040)], dirs, dll=True)
    return {"ctor": site_ctor, "field": site_field, "unknown": site_unknown, "self": site_self,
            "choose": site_choose, "guarded": site_guarded, "join": site_join,
            "not_indirect": not_indirect, "global": site_global, "function": site_function,
            "returned": site_returned, "written": site_written, "callers": site_callers,
            "pointed": site_pointed, "nested": site_nested, "virtual": site_virtual, "element": site_element,
            "after_literal": site_after_literal, **holder_sites,
            "speak_a": funcs["SpeakA"], "speak_d": funcs["SpeakD"], "shop_get": shop_get,
            "drive_c": funcs["DriveC"]}


# The routines Caller can hand the address of its record to, before Use reads the field at +8.
RECORD_MODES = ("plain", "reader", "writer", "other-field", "fill-short", "fill-long", "movs-short",
                "movs-long", "shortstring", "const-pointer", "unknown", "keeps", "kept", "kept-writer",
                "passed-on", "passed-on-writer", "constructor", "indirect", "reserve", "export", "export-writer",
                "export-missing", "use-local", "use-xchg", "use-handler", "via-jump")
# The modes whose run opens the package that exports Clear and Wipe.
RECORD_WITH_CORE = ("export", "export-writer")


def build_record(path, mode):
    """Write a fixture where Caller stores a new TDog in the field +8 of a record on its stack and
    hands the record's address in eax to Use, an unnamed function that calls slot 0 on that field,
    and return the addresses. Before that, Caller hands the address to Step, which, by mode:
    "plain" isn't called, "reader" only reads the field, "writer" stores a new TCar in it,
    "other-field" stores the TCar at +0x10, "fill-short" and "fill-long" call FillChar for 8 and
    0x10 bytes, "movs-short" and "movs-long" copy 2 and 3 dwords there with rep movsd, "shortstring"
    passes it to an import that takes a var ShortString[2], "const-pointer" to one that takes a
    pointer to const, "unknown" to an import whose parameters the name doesn't give, and "keeps"
    stores it in a global. With "kept" and "kept-writer", Step keeps it in a local of its own and
    clears +0x10 or +8 through what it reads back, and with "passed-on" and "passed-on-writer" it
    hands it in eax to Inner, which clears one of them. The address stays only in ecx while Step
    calls the imported constructor of TBox ("constructor") or slot 0 of a new TDog ("indirect"),
    which with "reserve" pushes ecx only to make room for a local. With "export", "export-writer" and
    "export-missing", Step calls the import Clear or Wipe, which build_core writes and which clear
    +0x10 or +8. With "use-local", Use keeps its parameter in a local and reads it back, with
    "use-xchg" it gets the record in ecx and runs the prologue loop that zeroes locals, ending in
    `xchg [ebp - 4], ecx`, and with "use-handler" it reads the local after a try block, where the
    exception handler leads too. With "via-jump", CallerB keeps a new TCar in the same field of its own
    record and reaches Use through Tramp, which ends in a tail jump. TDog.Make is a class method that calls slot 0 on its TCar
    parameter in edx, and TDog.Kind one that calls slot 0 on the class reference in eax."""
    data = Section(DATA_RVA)
    text = Section(TEXT_RVA)
    text.pad_to(0x10)
    imported = ["@System@@FillChar$qqrpvi4Char", "@Ucore@Fill$qqrr26System@%SmallString$iuc$2%",
                "@Ucore@Peek$qqrpxv", "@Ucore@Grab$qqrv", "@Ucore@Clear$qqrpv", "@Ucore@Wipe$qqrpv",
                "@Ucore@TBox@$bctr$qqrv"]
    imp_rva, imp_size, slots = imports(data, "core.bpl", imported)
    thunks = {}
    for name in imported:
        text.align(4, b"\xcc")
        thunks[name] = text.put(b"\xff\x25")
        text.ptr(slots[name])

    def call(target):
        text.put(b"\xe8" + struct.pack("<i", target - (text.va + 5)))

    funcs = {}
    for name in ("SpeakD", "DriveC", "DogCreate", "CarCreate"):
        text.align(16, b"\xcc")
        # With "reserve", push ecx and pop ecx make room for a local, as a method with one does.
        funcs[name] = text.put(b"\x55\x8b\xec" + (b"\x51\x59" if name == "SpeakD" and mode == "reserve" else b"") + b"\x5d\xc3")
    _, dog_cell = vmt(data, "TDog", virtuals=[funcs["SpeakD"]])
    _, car_cell = vmt(data, "TCar", virtuals=[funcs["DriveC"]])
    data.align()
    source = data.put(b"\0" * 16)

    inner = None
    if mode.startswith("passed-on"):
        text.align(16, b"\xcc")
        inner = text.put(b"\x55\x8b\xec\xc7\x40" + (b"\x08" if mode == "passed-on-writer" else b"\x10")
                         + b"\x00\x00\x00\x00\x5d\xc3")      # mov dword [eax + d], 0
    text.align(16, b"\xcc")
    step = text.put(b"\x55\x8b\xec")
    if mode.startswith("kept"):
        text.put(b"\x51\x89\x45\xfc\x8b\x55\xfc\xc7\x42")   # push ecx; mov [ebp - 4], eax; mov edx, [ebp - 4]
        text.put((b"\x08" if mode == "kept-writer" else b"\x10") + b"\x00\x00\x00\x00\x59")  # mov dword [edx + d], 0; pop ecx
    elif inner:
        call(inner)
    elif mode == "constructor":
        text.put(b"\x8b\xc8\xb2\x01\xa1")                    # mov ecx, eax; mov dl, 1; mov eax, [cell]
        text.ptr(car_cell)
        call(thunks["@Ucore@TBox@$bctr$qqrv"])
    elif mode in ("indirect", "reserve"):
        text.put(b"\x53\x8b\xd8\xb2\x01\xa1")                # push ebx; mov ebx, eax; mov dl, 1; mov eax, [cell]
        text.ptr(dog_cell)
        call(funcs["DogCreate"])
        text.put(b"\x8b\xcb\x8b\x10\xff\x12\x5b")              # mov ecx, ebx; mov edx, [eax]; call [edx]; pop ebx
    elif mode.startswith("export"):
        call(thunks["@Ucore@Wipe$qqrpv" if mode == "export-writer" else "@Ucore@Clear$qqrpv"])
    elif mode == "reader":
        text.put(b"\x8b\x50\x08")                               # mov edx, [eax + 8]
    elif mode in ("writer", "other-field"):
        text.put(b"\x53\x8b\xd8\xb2\x01\xa1")                   # push ebx; mov ebx, eax; mov dl, 1; mov eax, [cell]
        text.ptr(car_cell)
        call(funcs["CarCreate"])
        text.put(b"\x89\x43" + (b"\x08" if mode == "writer" else b"\x10") + b"\x5b")  # mov [ebx + d], eax; pop ebx
    elif mode in ("fill-short", "fill-long"):
        text.put(b"\xba" + struct.pack("<I", 8 if mode == "fill-short" else 0x10) + b"\x33\xc9")  # mov edx, n; xor ecx, ecx
        call(thunks["@System@@FillChar$qqrpvi4Char"])
    elif mode in ("movs-short", "movs-long"):
        text.put(b"\x56\x57\x8b\xf8\xbe")                       # push esi; push edi; mov edi, eax; mov esi, source
        text.ptr(source)
        text.put(b"\xb9" + struct.pack("<I", 2 if mode == "movs-short" else 3) + b"\xf3\xa5\x5f\x5e")  # mov ecx, n; rep movsd
    elif mode == "shortstring":
        call(thunks["@Ucore@Fill$qqrr26System@%SmallString$iuc$2%"])
    elif mode == "const-pointer":
        call(thunks["@Ucore@Peek$qqrpxv"])
    elif mode == "unknown":
        call(thunks["@Ucore@Grab$qqrv"])
    elif mode == "keeps":
        text.put(b"\xa3")                                       # mov [global], eax
        text.ptr(data.u32(0))
    text.put(b"\x5d\xc3")

    text.align(16, b"\xcc")
    use = text.put(b"\x55\x8b\xec")
    if mode == "use-local":
        text.put(b"\x51\x89\x45\xfc\x8b\x45\xfc")              # push ecx; mov [ebp - 4], eax; mov eax, [ebp - 4]
    elif mode == "use-xchg":
        text.put(b"\x51\xb9\x02\x00\x00\x00")                # push ecx; mov ecx, 2
        text.put(b"\x6a\x00\x6a\x00\x49\x75\xf9")             # push 0; push 0; dec ecx; jne back
        text.put(b"\x87\x4d\xfc\x8b\xc1")                    # xchg [ebp - 4], ecx; mov eax, ecx
    elif mode == "use-handler":
        text.put(b"\x51\x89\x45\xfc\x33\xc0\x55\x68")          # push ecx; mov [ebp - 4], eax; xor eax, eax; push ebp; push handler
        handler_at = len(text.buf)
        text.ptr(0xFFFFFFFF)
        text.put(b"\x64\xff\x30\x64\x89\x20")                # push fs:[eax]; mov fs:[eax], esp
        text.put(b"\x33\xc0\x5a\x59\x59\x64\x89\x10\xeb\x02")  # close the frame; jmp past the handler
        struct.pack_into("<I", text.buf, handler_at, text.va)
        text.put(b"\xeb\x00\x8b\x45\xfc")                    # the handler jumps on; mov eax, [ebp - 4]
    text.put(b"\x8b\x40\x08\x8b\x10")                       # mov eax, [eax + 8]; mov edx, [eax]
    site = text.put(b"\xff\x12")
    text.put(b"\x8b\xe5\x5d\xc3")                          # mov esp, ebp; pop ebp; ret

    text.align(16, b"\xcc")
    make = text.put(b"\x55\x8b\xec\x8b\xc2\x8b\x10")         # mov eax, edx; mov edx, [eax]
    site_param = text.put(b"\xff\x12")
    text.put(b"\x5d\xc3")
    text.align(16, b"\xcc")
    kind = text.put(b"\x55\x8b\xec\x8b\x10")                 # mov edx, [eax]
    site_class = text.put(b"\xff\x12")
    text.put(b"\x5d\xc3")

    text.align(16, b"\xcc")
    caller = text.put(b"\x55\x8b\xec\x83\xec\x40\xb2\x01\xa1")  # sub esp, 0x40; mov dl, 1; mov eax, [cell]
    text.ptr(dog_cell)
    call(funcs["DogCreate"])
    text.put(b"\x89\x45\xe8")                                   # mov [ebp - 0x18], eax, the field +8 of [ebp - 0x20]
    if mode != "plain" and not mode.startswith("use-"):
        text.put(b"\x8d\x45\xe0")                               # lea eax, [ebp - 0x20]
        call(step)
    text.put(b"\x8d\x4d\xe0" if mode == "use-xchg" else b"\x8d\x45\xe0")  # lea ecx or eax, [ebp - 0x20]
    call(use)
    text.put(b"\x8b\xe5\x5d\xc3")
    caller_b = None
    if mode == "via-jump":
        text.align(16, b"\xcc")
        tramp = text.put(b"\x55\x8b\xec\x5d")                   # push ebp; mov ebp, esp; pop ebp
        text.put(b"\xe9" + struct.pack("<i", use - (text.va + 5)))  # jmp Use, with eax as it came
        text.align(16, b"\xcc")
        caller_b = text.put(b"\x55\x8b\xec\x83\xec\x40\xb2\x01\xa1")
        text.ptr(car_cell)
        call(funcs["CarCreate"])
        text.put(b"\x89\x45\xe8\x8d\x45\xe0")                   # mov [ebp - 0x18], eax; lea eax, [ebp - 0x20]
        call(tramp)
        text.put(b"\x8b\xe5\x5d\xc3")

    names = {"@Urecord@TDog@Speak$qqrv": funcs["SpeakD"], "@Urecord@TCar@Drive$qqrv": funcs["DriveC"],
             "@Urecord@TDog@$bctr$qqrv": funcs["DogCreate"], "@Urecord@TCar@$bctr$qqrv": funcs["CarCreate"],
             "@Urecord@Caller$qqrv": caller,
             "@Urecord@TDog@Make$qqrp17System@TMetaClassp12Urecord@TCar": make,
             "@Urecord@TDog@Kind$qqrp17System@TMetaClass": kind}
    if caller_b:
        names["@Urecord@CallerB$qqrv"] = caller_b
    dirs = {0: exports(data, "record.bpl", names), 1: (imp_rva, imp_size)}
    reloc = relocations(text.relocs + data.relocs)
    dirs[5] = (RELOC_RVA, len(reloc))
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                    (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".reloc", RELOC_RVA, reloc, 0x42000040)], dirs, dll=True)
    return {"site": site, "site_param": site_param, "site_class": site_class,
            "speak_d": funcs["SpeakD"], "drive_c": funcs["DriveC"]}


def build_pair(path):
    """Write a fixture where Caller keeps a new TDog in the field +8 of two records on its stack,
    [ebp - 0x20] and [ebp - 0x40], and hands their addresses to Step in eax and edx. Step only reads
    the field of the first and stores a new TCar in the field of the second. Caller then calls slot 0
    on each field, first on the one of [ebp - 0x20] (site_a), then on the other (site_b)."""
    data = Section(DATA_RVA)
    text = Section(TEXT_RVA)
    text.pad_to(0x10)

    def call(target):
        text.put(b"\xe8" + struct.pack("<i", target - (text.va + 5)))

    funcs = {}
    for name in ("SpeakD", "DriveC", "DogCreate", "CarCreate"):
        text.align(16, b"\xcc")
        funcs[name] = text.put(b"\x55\x8b\xec\x5d\xc3")
    _, dog_cell = vmt(data, "TDog", virtuals=[funcs["SpeakD"]])
    _, car_cell = vmt(data, "TCar", virtuals=[funcs["DriveC"]])

    text.align(16, b"\xcc")
    step = text.put(b"\x55\x8b\xec\x53\x8b\x48\x08\x8b\xda\xb2\x01\xa1")  # push ebx; mov ecx, [eax + 8]; mov ebx, edx
    text.ptr(car_cell)
    call(funcs["CarCreate"])
    text.put(b"\x89\x43\x08\x5b\x5d\xc3")                         # mov [ebx + 8], eax; pop ebx

    text.align(16, b"\xcc")
    caller = text.put(b"\x55\x8b\xec\x83\xec\x40\xb2\x01\xa1")    # sub esp, 0x40; mov dl, 1; mov eax, [cell]
    text.ptr(dog_cell)
    call(funcs["DogCreate"])
    text.put(b"\x89\x45\xe8\xb2\x01\xa1")                         # mov [ebp - 0x18], eax
    text.ptr(dog_cell)
    call(funcs["DogCreate"])
    text.put(b"\x89\x45\xc8\x8d\x45\xe0\x8d\x55\xc0")             # mov [ebp - 0x38], eax; lea eax, [ebp - 0x20]; lea edx, [ebp - 0x40]
    call(step)
    text.put(b"\x8b\x45\xe8\x8b\x10")                             # mov eax, [ebp - 0x18]; mov edx, [eax]
    site_a = text.put(b"\xff\x12")
    text.put(b"\x8b\x45\xc8\x8b\x10")                             # mov eax, [ebp - 0x38]; mov edx, [eax]
    site_b = text.put(b"\xff\x12")
    text.put(b"\x8b\xe5\x5d\xc3")

    names = {"@Upair@TDog@Speak$qqrv": funcs["SpeakD"], "@Upair@TCar@Drive$qqrv": funcs["DriveC"],
             "@Upair@TDog@$bctr$qqrv": funcs["DogCreate"], "@Upair@TCar@$bctr$qqrv": funcs["CarCreate"],
             "@Upair@Caller$qqrv": caller}
    dirs = {0: exports(data, "pair.bpl", names)}
    reloc = relocations(text.relocs + data.relocs)
    dirs[5] = (RELOC_RVA, len(reloc))
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                    (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".reloc", RELOC_RVA, reloc, 0x42000040)], dirs, dll=True)
    return {"site_a": site_a, "site_b": site_b, "speak_d": funcs["SpeakD"], "drive_c": funcs["DriveC"]}


def build_core(path):
    """Write the package that exports Clear and Wipe, which clear the dword at +0x10 and at +8 of
    the record whose address comes in eax."""
    data = Section(DATA_RVA)
    text = Section(TEXT_RVA)
    text.pad_to(0x10)
    clear = text.put(b"\x55\x8b\xec\xc7\x40\x10\x00\x00\x00\x00\x5d\xc3")  # mov dword [eax + 0x10], 0
    text.align(16, b"\xcc")
    wipe = text.put(b"\x55\x8b\xec\xc7\x40\x08\x00\x00\x00\x00\x5d\xc3")   # mov dword [eax + 8], 0
    dirs = {0: exports(data, "core.bpl", {"@Ucore@Clear$qqrpv": clear, "@Ucore@Wipe$qqrpv": wipe})}
    reloc = relocations(text.relocs + data.relocs)
    dirs[5] = (RELOC_RVA, len(reloc))
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                    (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".reloc", RELOC_RVA, reloc, 0x42000040)], dirs, dll=True)


def build_frame(path, finalized, escaped=-0x30, rewrite=False):
    """Write a fixture where Outer keeps a new TDog in [ebp - 4] and calls Nested, which hands the
    address of Outer's [ebp + escaped] to Grab, an import whose parameters the name doesn't give,
    before Outer calls slot 0 on [ebp - 4]. With finalized, the finally block of Outer clears the
    string at [ebp - 8], so what Grab gets reaches at most that variable. With rewrite, Outer stores
    another new TDog in [ebp - 4] after Nested and then calls Pick, another such import, which can
    write through an address Grab kept."""
    data = Section(DATA_RVA)
    text = Section(TEXT_RVA)
    text.pad_to(0x10)
    imported = ["@System@@LStrClr$qqrr17System@AnsiString", "@Ucore@Grab$qqrv", "@Ucore@Pick$qqrv"]
    imp_rva, imp_size, slots = imports(data, "core.bpl", imported)
    thunks = {}
    for name in imported:
        text.align(4, b"\xcc")
        thunks[name] = text.put(b"\xff\x25")
        text.ptr(slots[name])

    def call(target):
        text.put(b"\xe8" + struct.pack("<i", target - (text.va + 5)))

    funcs = {}
    for name in ("SpeakD", "DogCreate"):
        text.align(16, b"\xcc")
        funcs[name] = text.put(b"\x55\x8b\xec\x5d\xc3")
    _, dog_cell = vmt(data, "TDog", virtuals=[funcs["SpeakD"]])

    text.align(16, b"\xcc")
    nested = text.put(b"\x55\x8b\xec\x8b\x45\x08\x83\xc0" + struct.pack("<b", escaped))  # mov eax, [ebp + 8]; add eax, escaped
    call(thunks["@Ucore@Grab$qqrv"])
    text.put(b"\x5d\xc3")

    text.align(16, b"\xcc")
    outer = text.put(b"\x55\x8b\xec\x83\xec\x40\x33\xc0\x55\x68")  # sub esp, 0x40; xor eax, eax; push ebp; push handler
    handler_at = len(text.buf)
    text.ptr(0xFFFFFFFF)
    text.put(b"\x64\xff\x30\x64\x89\x20\xb2\x01\xa1")          # push fs:[eax]; mov fs:[eax], esp; mov dl, 1; mov eax, [cell]
    text.ptr(dog_cell)
    call(funcs["DogCreate"])
    text.put(b"\x89\x45\xfc\x55")                                # mov [ebp - 4], eax; push ebp
    call(nested)
    text.put(b"\x59")                                           # pop ecx
    if rewrite:
        text.put(b"\xb2\x01\xa1")
        text.ptr(dog_cell)
        call(funcs["DogCreate"])
        text.put(b"\x89\x45\xfc")                               # mov [ebp - 4], eax
        call(thunks["@Ucore@Pick$qqrv"])
    text.put(b"\x8b\x45\xfc\x8b\x10")                           # mov eax, [ebp - 4]; mov edx, [eax]
    site = text.put(b"\xff\x12")
    text.put(b"\x33\xc0\x5a\x59\x59\x64\x89\x10\x68")            # close the frame; push the epilogue
    epilogue_at = len(text.buf)
    text.ptr(0xFFFFFFFF)
    finally_block = text.va
    if finalized:
        text.put(b"\x8d\x45\xf8")                                # lea eax, [ebp - 8]
        call(thunks["@System@@LStrClr$qqrr17System@AnsiString"])
    text.put(b"\xc3")
    struct.pack_into("<I", text.buf, handler_at, text.va)
    text.put(b"\xeb" + bytes([(finally_block - (text.va + 2)) & 0xFF]))  # the handler runs the finally block
    struct.pack_into("<I", text.buf, epilogue_at, text.va)
    text.put(b"\x8b\xe5\x5d\xc3")                                # mov esp, ebp; pop ebp; ret

    names = {"@Uframe@TDog@Speak$qqrv": funcs["SpeakD"], "@Uframe@TDog@$bctr$qqrv": funcs["DogCreate"],
             "@Uframe@Outer$qqrv": outer}
    dirs = {0: exports(data, "frame.bpl", names), 1: (imp_rva, imp_size)}
    reloc = relocations(text.relocs + data.relocs)
    dirs[5] = (RELOC_RVA, len(reloc))
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                    (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".reloc", RELOC_RVA, reloc, 0x42000040)], dirs, dll=True)
    return {"site": site, "speak_d": funcs["SpeakD"]}


def build_tables(path, pad=0x10, step=b"\x48", export_cases=False):
    """Write a fixture with the type info of an enumeration and of a subrange of it, and two
    case jumps, one through a single table and one through a byte table first. Returns the
    addresses the tests check. pad moves the code, and step is the instruction that changes the
    selector before the first case (dec eax)."""
    data = Section(DATA_RVA)
    text = Section(TEXT_RVA)
    text.pad_to(pad)
    data.align()
    # tkEnumeration, name, OrdType, MinValue and MaxValue, then the cell of the base type, which
    # is the type itself, and the names.
    color = data.put(bytes([3]) + short_string("TColorish") + bytes([1]) + struct.pack("<ii", 0, 2))
    base_cell = data.va
    data.u32(0)
    for n in ("clRed", "clGreen", "clBlue"):
        data.put(short_string(n))
    data.align()
    cell = data.ptr(color)
    struct.pack_into("<I", data.buf, base_cell - IMAGE_BASE - DATA_RVA, cell)
    data.relocs.append(base_cell - IMAGE_BASE)
    data.align()
    # A subrange has the cell of its base type and no names.
    warm = data.put(bytes([3]) + short_string("TWarm") + bytes([1]) + struct.pack("<ii", 0, 1))
    data.ptr(cell)
    data.put(b"\0" * 8)

    def label(at, target):
        """Fill the rel8 of the jump whose operand byte is at the text offset at."""
        text.buf[at] = (target - (IMAGE_BASE + TEXT_RVA + at + 1)) & 0xFF

    text.align(16, b"\xcc")
    plain = text.put(b"\x55\x8b\xec" + step)                # push ebp; mov ebp, esp; dec eax
    text.put(b"\x83\xf8\x02\x77\x00")                       # cmp eax, 2; ja (default)
    ja_plain = len(text.buf) - 1
    jmp_plain = text.put(b"\xff\x24\x85")                    # jmp dword [eax*4 + table]
    disp_plain = text.ptr(0)
    table_plain = text.va
    for _ in range(3):
        text.ptr(0)
    one = text.put(b"\x90")
    two = text.put(b"\x90")
    default_plain = text.put(b"\x5d\xc3")
    for k, target in enumerate((one, two, one)):
        struct.pack_into("<I", text.buf, table_plain - IMAGE_BASE - TEXT_RVA + 4 * k, target)
    struct.pack_into("<I", text.buf, disp_plain - IMAGE_BASE - TEXT_RVA, table_plain)
    label(ja_plain, default_plain)

    text.align(16, b"\xcc")
    two_level = text.put(b"\x55\x8b\xec\x83\xe0\x7f")       # push ebp; mov ebp, esp; and eax, 0x7f
    text.put(b"\x83\xf8\x03\x77\x00")                       # cmp eax, 3; ja (default)
    ja_two = len(text.buf) - 1
    text.put(b"\x8a\x80")                                   # mov al, byte [eax + bytes]
    disp_bytes = text.ptr(0)
    jmp_two = text.put(b"\xff\x24\x85")
    disp_two = text.ptr(0)
    table_two = text.va
    text.ptr(0)
    text.ptr(0)
    first = text.put(b"\x90")
    second = text.put(b"\x90")
    default_two = text.put(b"\x5d\xc3")
    index = text.put(bytes([1, 0, 0, 1]))
    struct.pack_into("<I", text.buf, disp_bytes - IMAGE_BASE - TEXT_RVA, index)
    struct.pack_into("<II", text.buf, table_two - IMAGE_BASE - TEXT_RVA, first, second)
    struct.pack_into("<I", text.buf, disp_two - IMAGE_BASE - TEXT_RVA, table_two)
    label(ja_two, default_two)
    # The pointers written above as zero placeholders hold addresses now, which
    # a linker relocates.
    text.relocs += [va - IMAGE_BASE for va in (disp_plain, disp_bytes, disp_two)]
    text.relocs += [table_plain - IMAGE_BASE + 4 * k for k in range(3)]
    text.relocs += [table_two - IMAGE_BASE + 4 * k for k in range(2)]

    reloc = relocations(sorted(set(text.relocs + data.relocs)))
    dirs = {5: (RELOC_RVA, len(reloc))}
    if export_cases:
        dirs[0] = exports(data, "tables.bpl", {"PlainCase": plain, "TwoLevelCase": two_level})
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                    (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".reloc", RELOC_RVA, reloc, 0x42000040)], dirs, dll=True)
    return {"color": color, "warm": warm, "jmp_plain": jmp_plain, "one": one, "two": two,
            "default_plain": default_plain, "jmp_two": jmp_two, "first": first, "second": second,
            "default_two": default_two, "plain": plain, "two_level": two_level}


BSS_RVA = 0x5000
AUDIT_GUID = bytes(range(0x40, 0x50))
LONG_CLASS = "TAuditClassWithAVeryLongNameForTests"   # 36 characters, so its length byte reads as '$'


def build_audit(path, pad=0x10, third_call="a"):
    """Write a fixture with the code that Delphi compilers lay out and that bpl-xref misread, and
    return the addresses the tests check. pad moves the code.

    The VMTs sit in the code section, as Delphi puts them, so what follows a VMT is code-like
    data: TA has one virtual method and is followed by TBB, whose published method table puts a
    code address at TA + 0xC, and TBase is followed by TSub, whose vmtSelfPtr lands at TBase +
    0xC. TBase implements an interface whose two stubs call its virtual method Get through the
    VMT, one with the register convention and one with stdcall, and TSub overrides Get. THost
    has object fields at +0x40, +0x48 and +0x4c: TOther's constructor writes a TA at +0x48 of
    its own instance, an unnamed function writes a TSub at +0x40 of an object it doesn't know,
    THost.Init writes a TSub at +0x48 and +0x4c, and THost.Fill hands the address of +0x4c on
    after IntfClear, as the compiler passes an out parameter. CaseOuter jumps through a table
    whose last entry, ending in a zero byte, runs into the cmp of a second case. Caller calls
    Callee, which has no prologue, and CallsLiteral calls a function without a prologue that
    loads a literal. Branchy reaches two labels with je and jne. The code points at a PWideChar,
    a PAnsiChar, an AnsiString #7 and into BSS, and the form TFAudit has a BeforePost event.
    Outer sets up a frame and jumps into a block that a relocated pointer also points at.
    TTwo implements two interfaces, with three and four methods, whose tables sit one after the
    other. CallsThree calls A, B and then A or B, as third_call says.
    """
    text = Section(TEXT_RVA)
    data = Section(DATA_RVA)
    text.pad_to(pad)
    imp_rva, imp_size, slots = imports(data, "rtl.bpl", ["@System@@IntfClear$qqrr44System@IInterface",
                                                       "@Uaudit@FillStorage$qqrpv"])
    names, a = {}, {}

    def func(code=b"\x55\x8b\xec", name=None):
        text.align(16, b"\xcc")
        va = text.put(code)
        if name:
            names[name] = va
        return va

    def call(target):
        text.put(b"\xe8" + struct.pack("<i", target - (text.va + 5)))

    for key, name in (("get_base", "@Uaudit@TBase@Get$qqrv"), ("get_sub", "@Uaudit@TSub@Get$qqrv"),
                      ("run_a", "@Uaudit@TA@Run$qqrv"), ("pub_bb", None), ("sub_create", "@Uaudit@TSub@$bctr$qqrv"),
                      ("a_create", "@Uaudit@TA@$bctr$qqrv"), ("form_show", None), ("before_post", None)):
        a[key] = func(name=name)
        text.put(b"\x5d\xc3")
    text.align(16, b"\xcc")
    # add eax, -8; push eax; mov eax, [eax]; mov eax, [eax]; xchg [esp], eax; ret
    a["stub_reg"] = text.put(b"\x83\xc0\xf8\x50\x8b\x00\x8b\x00\x87\x04\x24\xc3")
    text.align(16, b"\xcc")
    # add dword [esp + 4], -8; mov eax, [esp + 4]; mov eax, [eax]; jmp dword [eax]
    a["stub_std"] = text.put(b"\x83\x44\x24\x04\xf8\x8b\x44\x24\x04\x8b\x00\xff\x20")

    text.align()
    vtable = text.ptr(a["stub_reg"])
    text.ptr(a["stub_std"])
    table = text.u32(1)
    text.put(AUDIT_GUID)
    text.ptr(vtable)
    text.u32(8)
    text.u32(0)
    a["ta"], ta_cell = vmt(text, "TA", virtuals=[a["run_a"]])
    vmt(text, "TBB", methods=[("Pub", a["pub_bb"])])
    a["tbase"], base_cell = vmt(text, "TBase", virtuals=[a["get_base"]], intf_table=table)
    a["tsub"], sub_cell = vmt(text, "TSub", base_cell, virtuals=[a["get_sub"]])
    vmt(text, "THost", size=0x50)
    vmt(text, "TOther", size=0x50)
    vmt(text, LONG_CLASS)
    vmt(text, "TFAudit", methods=[("FormShow", a["form_show"]), ("OrdersBeforePost", a["before_post"])])
    for key in ("method_a", "method_b", "fourth_b"):
        a[key] = func(name=f"@Uaudit@TTwo@{key}$qqrv")
        text.put(b"\x5d\xc3")
    stubs = {}
    for key in ("method_a", "method_b", "fourth_b"):
        text.align(16, b"\xcc")
        stubs[key] = text.put(b"\x83\xc0\xf8\xe9" + struct.pack("<i", a[key] - (text.va + 8)))  # add eax, -8; jmp
    text.align()
    first = text.va
    for _ in range(3):
        text.ptr(stubs["method_a"])
    second = text.va
    for key in ("method_b", "method_b", "method_b", "fourth_b"):
        text.ptr(stubs[key])
    two = text.u32(2)
    for guid, vtable in ((AUDIT_GUID[::-1], first), (bytes(16), second)):
        text.put(guid)
        text.ptr(vtable)
        text.u32(8)
        text.u32(0)
    vmt(text, "TTwo", intf_table=two)

    def unknown_site(offset):
        func()
        text.put(b"\x8b\x10")                                          # mov edx, [eax]
        site = text.put(b"\xff\x52" + bytes([offset]) if offset else b"\xff\x12")
        text.put(b"\x5d\xc3")
        return site

    a["site_slot0"], a["site_slot4"], a["site_slotc"] = unknown_site(0), unknown_site(4), unknown_site(0xC)

    def store(cell, create, offset):
        """push ebx; mov ebx, eax; mov dl, 1; mov eax, [cell]; call create; mov [ebx + offset], eax"""
        text.put(b"\x53\x8b\xd8\xb2\x01\xa1")
        text.ptr(cell)
        call(create)
        text.put(b"\x89\x43" + bytes([offset]))

    func(name="@Uaudit@TOther@$bctr$qqrv")
    store(ta_cell, a["a_create"], 0x48)
    text.put(b"\x8b\xc3\x5b\x5d\xc3")
    func()
    store(sub_cell, a["sub_create"], 0x40)
    text.put(b"\x5b\x5d\xc3")
    func(name="@Uaudit@THost@Init$qqrv")
    store(sub_cell, a["sub_create"], 0x48)
    text.put(b"\x89\x43\x4c\x5b\x5d\xc3")
    func(b"\x55\x8b\xec\x53\x8b\xd8\x8b\xc3\x83\xc0\x4c\xff\x15", "@Uaudit@THost@Fill$qqrv")
    text.ptr(slots["@System@@IntfClear$qqrr44System@IInterface"])
    text.put(b"\x50\xff\x15")                                          # push eax; call [FillStorage]
    text.ptr(slots["@Uaudit@FillStorage$qqrpv"])
    text.put(b"\x5b\x5d\xc3")
    for offset in (0x40, 0x48, 0x4c):
        func(name=f"@Uaudit@THost@Use{offset:X}$qqrv")
        text.put(b"\x8b\x40" + bytes([offset]) + b"\x8b\x10")         # mov eax, [eax + offset]; mov edx, [eax]
        a[f"site_field{offset:x}"] = text.put(b"\xff\x12")
        text.put(b"\x5d\xc3")

    def label(at, target):
        text.buf[at] = (target - (IMAGE_BASE + TEXT_RVA + at + 1)) & 0xFF

    func(name="@Uaudit@CaseOuter$qqri")
    text.put(b"\x83\xf8\x07\x77\x00")                                  # cmp eax, 7; ja
    ja_outer = len(text.buf) - 1
    text.put(b"\xff\x24\x85")
    disp_outer = text.ptr(0)
    table_outer = text.va
    for _ in range(8):
        text.ptr(0)
    inner = text.put(b"\x83\xf8\x1c\x77\x00")                          # cmp eax, 0x1c; ja
    ja_inner = len(text.buf) - 1
    a["jmp_inner"] = text.put(b"\xff\x24\x85")
    disp_inner = text.ptr(0)
    table_inner = text.va
    for _ in range(29):
        text.ptr(0)
    body = text.put(b"\x90")
    a["outer_default"] = text.put(b"\x5d\xc3")
    a["inner_default"] = text.put(b"\x33\xc0\x5d\xc3")
    for k in range(8):
        struct.pack_into("<I", text.buf, table_outer - IMAGE_BASE - TEXT_RVA + 4 * k, inner if k == 0 else body)
    for k in range(29):
        struct.pack_into("<I", text.buf, table_inner - IMAGE_BASE - TEXT_RVA + 4 * k, body)
    struct.pack_into("<I", text.buf, disp_outer - IMAGE_BASE - TEXT_RVA, table_outer)
    struct.pack_into("<I", text.buf, disp_inner - IMAGE_BASE - TEXT_RVA, table_inner)
    label(ja_outer, a["outer_default"])
    label(ja_inner, a["inner_default"])

    text.align(16, b"\xcc")
    a["callee"] = text.put(b"\x53\x8b\xd8\x5b\xc3")                    # push ebx; mov ebx, eax; pop ebx; ret
    text.align(16, b"\xcc")
    callee_a = text.put(b"\xb8\x01\x00\x00\x00\xc3")                 # mov eax, 1; ret
    text.align(16, b"\xcc")
    callee_b = text.put(b"\xb8\x02\x00\x00\x00\xc3")                 # mov eax, 2; ret
    a["calls_three"] = func(name="@Uaudit@CallsThree$qqrv")
    for target in (callee_a, callee_b, callee_a if third_call == "a" else callee_b):
        call(target)
    text.put(b"\x5d\xc3")
    block_literal = ansi_literal(data, b"Internal block literal")
    a["outer"] = func(b"\x55\x8b\xec\xeb\x0b", "@Uaudit@Outer$qqrv")   # push ebp; mov ebp, esp; jmp block
    text.put(b"\x90" * 11)
    a["block"] = text.put(b"\xb8")                                    # mov eax, offset literal; pop ebp; ret
    text.ptr(block_literal)
    text.put(b"\x5d\xc3")
    a["caller"] = func()
    call(a["callee"])
    text.put(b"\x5d\xc3")

    literal = ansi_literal(data, b"Audit literal")
    bell = ansi_literal(data, b"\x07")
    text.align(16, b"\xcc")
    a["loads_literal"] = text.put(b"\x53\xb8")                         # push ebx; mov eax, offset literal
    text.ptr(literal)
    text.put(b"\x5b\xc3")
    func(name="@Uaudit@CallsLiteral$qqrv")
    call(a["loads_literal"])
    text.put(b"\x5d\xc3")

    # mov eax, 0x274 holds the bytes of je +2 in its immediate, a jump to the pop ebp after it.
    a["fake_jump"] = func(b"\x55\x8b\xec\xb8\x74\x02\x00\x00", "@Uaudit@FakeJump$qqrv")
    a["after_fake_jump"] = text.put(b"\x5d\xc3")
    a["branchy"] = func(b"\x55\x8b\xec\x85\xc0\x74\x02\x33\xc0", "@Uaudit@Branchy$qqri")
    a["after_je"] = text.put(b"\x85\xc0\x0f\x85\x02\x00\x00\x00\x33\xc0")
    a["after_jne"] = text.put(b"\x5d\xc3")

    text.align()
    wide = text.put("Software\\Audit\\Key".encode("utf-16-le") + b"\0\0")
    text.align()
    narrow = text.put(b"kernel32.dll\0")
    a["strings"] = func(name="@Uaudit@Strings$qqrv")
    text.put(b"\x68")
    text.ptr(wide)
    text.put(b"\xba")
    text.ptr(narrow)
    text.put(b"\xb8")
    text.ptr(bell)
    text.put(b"\xa1")
    text.ptr(IMAGE_BASE + BSS_RVA + 0x4E)                              # a variable in BSS
    text.put(b"\x5d\xc3")
    data.align()
    data.ptr(a["block"])                                              # a pointer into Outer's block

    # An enumeration declared inside a class has the dotted name in its type info.
    data.align()
    a["kind"] = data.put(bytes([3]) + short_string("TOwner.TKind") + bytes([1]) + struct.pack("<ii", 0, 1))
    base_slot = data.va
    data.u32(0)
    data.put(short_string("kFirst") + short_string("kSecond"))
    data.align()
    cell = data.ptr(a["kind"])
    struct.pack_into("<I", data.buf, base_slot - IMAGE_BASE - DATA_RVA, cell)
    data.relocs.append(base_slot - IMAGE_BASE)

    form = b"TPF0" + dfm_object("TFAudit", "FAudit", [dfm_ident("OnShow", "FormShow")], [
        dfm_object("TClientDataSet", "Orders", [dfm_ident("BeforePost", "OrdersBeforePost"),
                                                dfm_ident("IndexType", "itDefault")]),
        dfm_object("TDataSource", "Source", [dfm_ident("DataSet", "Orders")]),
    ])
    rsrc = resources({RT_RCDATA: {"TFAUDIT": form}})
    dirs = {0: exports(data, "audit.bpl", names), 1: (imp_rva, imp_size), 2: (RSRC_RVA, len(rsrc))}
    reloc = relocations(sorted(set(text.relocs + data.relocs)))
    dirs[5] = (RELOC_RVA, len(reloc))
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                    (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".rsrc", RSRC_RVA, rsrc, 0x40000040),
                    (b".reloc", RELOC_RVA, reloc, 0x42000040),
                    (b".bss", BSS_RVA, b"", 0xC0000080, 0x200)], dirs, dll=True)
    return a



def case_with_embedded_prologue(default):
    """Code whose mov operand contains a fake prologue and dec eax before a case."""
    text = Section(TEXT_RVA)
    start = text.put(b"\x90" * 17)
    text.put(bytes.fromhex("c7 80 90 55 8b ec 90 90 90 48 83 f8 01 77 32"))
    site = text.put(bytes.fromhex("ff 24 85"))
    text.ptr(start + 0x40)
    text.pad_to(0x40)
    text.ptr(start + 0x50)
    text.ptr(start + 0x51)
    text.pad_to(0x50)
    text.put(b"\xc3\xc3" + default)
    return text, site, start + 0x14


def build_unsure(path):
    """Write a fixture where what the tool reads has no evidence of its bounds, and return the
    addresses the tests check. A case jump follows mov ecx, 0x48909090 at the start of the code,
    with no function start, so the 0x48 of the immediate reads as dec eax from starts inside the
    mov. TOpen implements two interfaces, the method table of the second sits after every other
    structure, and a code pointer follows its four slots."""
    text, data = Section(TEXT_RVA), Section(DATA_RVA)
    text.put(b"\xb9\x90\x90\x90\x48\x83\xf8\x01\x77\x00")    # mov ecx, 0x48909090; cmp eax, 1; ja
    ja = len(text.buf) - 1
    a = {"case": text.put(b"\xff\x24\x85")}
    disp = text.ptr(0)
    table = text.va
    text.ptr(0)
    text.ptr(0)
    one = text.put(b"\x90")
    default = text.put(b"\xc3")
    for k in range(2):
        struct.pack_into("<I", text.buf, table - IMAGE_BASE - TEXT_RVA + 4 * k, one)
    struct.pack_into("<I", text.buf, disp - IMAGE_BASE - TEXT_RVA, table)
    text.buf[ja] = (default - (IMAGE_BASE + TEXT_RVA + ja + 1)) & 0xFF
    for key in ("method_a", "method_b", "fourth_b", "beyond"):
        text.align(16, b"\xcc")
        a[key] = text.put(b"\x31\xc0\xc3")                          # xor eax, eax; ret
    text.align(16, b"\xcc")
    a["site"] = text.put(b"\x55\x8b\xec\x8b\x10\xff\x52\x10\x5d\xc3") + 5   # call [edx + 0x10]
    first = text.va
    for _ in range(3):
        text.ptr(a["method_a"])
    intf = text.u32(2)
    text.put(b"A" * 16)
    text.ptr(first)
    text.u32(8)
    text.u32(0)
    text.put(b"B" * 16)
    second_slot = text.ptr(0)
    text.u32(12)
    text.u32(0)
    vmt(text, "TOpen", intf_table=intf)
    text.align()
    second = text.va
    for key in ("method_b", "method_b", "method_b", "fourth_b", "beyond"):
        text.ptr(a[key])
    struct.pack_into("<I", text.buf, second_slot - IMAGE_BASE - TEXT_RVA, second)
    names = {"@Uopen@TOpen@" + key + "$qqrv": a[key] for key in ("method_a", "method_b", "fourth_b", "beyond")}
    names["@Uopen@Caller$qqrv"] = a["site"] - 5
    ex = exports(data, "open.bpl", names)
    reloc = relocations(sorted(set(text.relocs + data.relocs)))
    write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020), (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                    (b".reloc", RELOC_RVA, reloc, 0x42000040)], {0: ex, 5: (RELOC_RVA, len(reloc))}, dll=True)
    return a


def patch(path, edit):
    """Change a built file in place. edit(pe, data) gets the parsed file and a bytearray of it."""
    pe = pefile.PE(path)
    data = bytearray(pe.__data__)
    edit(pe, data)
    pe.close()
    with open(path, "wb") as fh:
        fh.write(data)


def run(*args):
    env = dict(os.environ, PYTHONIOENCODING="utf-8")
    r = subprocess.run([sys.executable, BPL_XREF, *args], capture_output=True, env=env, timeout=60)
    # Windows writes text-mode output with CRLF.
    return (r.returncode, r.stdout.decode("utf-8").replace("\r\n", "\n"),
            r.stderr.decode("utf-8").replace("\r\n", "\n"))


class Fixtures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.bpl = os.path.join(cls.tmp.name, "orders.bpl")
        cls.exe = os.path.join(cls.tmp.name, "orders.exe")
        cls.bare = os.path.join(cls.tmp.name, "norelocs.exe")
        cls.unicode = os.path.join(cls.tmp.name, "d2009.exe")
        cls.at = build(cls.bpl, with_exports=True, with_relocs=True)
        build(cls.exe, with_exports=False, with_relocs=True)
        build(cls.bare, with_exports=False, with_relocs=False)
        cls.at_unicode = build(cls.unicode, with_exports=False, with_relocs=True, slot_count=22)
        cls.translated = os.path.join(cls.tmp.name, "translated.exe")
        cls.at_translated = build(cls.translated, with_exports=False, with_relocs=True, strings={
            0x409: string_block(["Invalid order %s", "Order saved"]),
            0x416: string_block(["Pedido inválido %s", "Pedido salvo"]),
        })

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def ok(self, *args):
        code, out, err = run(*args)
        self.assertEqual(code, 0, err)
        return out


class StrTest(Fixtures):
    def test_cp1252_literal_and_its_reference(self):
        out = self.ok("str", self.bpl, LITERAL)
        self.assertIn(f"{LITERAL!r} (cp1252, AnsiString literal) at 0x{self.at['literal']:08x}", out)
        self.assertIn(f"    ref 0x{REF_LITERAL:08x}", out)
        self.assertIn(f"function 0x{VA_POST:08x}", out)
        self.assertIn("prev export 0x%08x @Uorders@TOrder@Post$qqrv" % VA_POST, out)

    def test_fragment_reports_the_literal_that_holds_it(self):
        for fragment in ("Pedido", "cancelado", "do – can"):
            with self.subTest(fragment):
                out = self.ok("str", self.bpl, fragment)
                self.assertIn(f"{fragment!r} in {LITERAL!r} at 0x{self.at['literal']:08x}", out)
                self.assertIn(f"    ref 0x{REF_LITERAL:08x}", out)
                self.assertNotIn("no direct references", out)

    def test_literal_reference_without_relocations(self):
        out = self.ok("str", self.bare, LITERAL)
        self.assertIn(f"    ref 0x{REF_LITERAL:08x}", out)

    def test_resourcestring_record_and_code(self):
        out = self.ok("str", self.bpl, "Invalid order")
        self.assertIn(f"'Invalid order' (resourcestring {FIRST_STRING_ID}) in 'Invalid order %s'", out)
        self.assertIn(f"    record 0x{self.at['record']:08x} @Uorders@SInvalidOrder", out)
        self.assertIn(f"    ref 0x{REF_RECORD:08x}", out)
        # The raw UTF-16 text inside the string table is not reported on its own.
        self.assertNotIn("utf-16-le", out)

    def test_resourcestring_without_references(self):
        for path in (self.exe, self.bare):
            out = self.ok("str", path, "Order saved")
            self.assertIn(f"(resourcestring {FIRST_STRING_ID + 1})", out)
            self.assertIn(f"    record 0x{self.at['unused_record']:08x}\n    no references", out)

    def test_resourcestring_without_relocations(self):
        out = self.ok("str", self.bare, "Invalid order %s")
        self.assertIn(f"    record 0x{self.at['record']:08x}", out)
        self.assertIn(f"    ref 0x{REF_RECORD:08x}", out)

    def test_resourcestring_in_each_language(self):
        for text, lang in (("Order saved", 0x409), ("Pedido salvo", 0x416)):
            with self.subTest(lang=lang):
                out = self.ok("str", self.translated, text)
                self.assertIn(f"{text!r} (resourcestring {FIRST_STRING_ID + 1}, language 0x{lang:04x})\n"
                              f"    record 0x{self.at_translated['unused_record']:08x}", out)

    def test_no_match(self):
        code, _, err = run("str", self.bpl, "Nothing like this")
        self.assertEqual(code, 1)
        self.assertIn("no match", err)


class FlagsTest(Fixtures):
    def test_thunk_and_cp1252_literal(self):
        out = self.ok("flags", self.bpl)
        self.assertIn(f"f+ thunk.Dialogs_ShowMessage_qqrx17System_AnsiString 6 @ 0x{IMAGE_BASE + TEXT_RVA + THUNK:08x}", out)
        self.assertIn(f"f+ str.Pedido___cancelado 18 @ 0x{self.at['literal']:08x}", out)

    def test_undefined_cp1252_byte_rejects_the_literal(self):
        self.assertNotIn("str.a_b", self.ok("flags", self.bpl))


class StringsTest(Fixtures):
    def test_literals_and_resourcestrings_sorted(self):
        lines = self.ok("strings", self.bpl).splitlines()
        self.assertEqual(lines, [
            f"ansi\t{LITERAL!r}",
            "resourcestring\t-\t'Order saved'",
            "resourcestring\t@Uorders@SInvalidOrder\t'Invalid order %s'",
        ])

    def test_records_without_exports(self):
        lines = self.ok("strings", self.exe).splitlines()
        self.assertIn("resourcestring\t-\t'Invalid order %s'", lines)
        self.assertIn(f"ansi\t{LITERAL!r}", lines)

    def test_every_language(self):
        lines = self.ok("strings", self.translated).splitlines()
        self.assertEqual([line for line in lines if line.startswith("resourcestring")], [
            "resourcestring\t-\t'Invalid order %s'",
            "resourcestring\t-\t'Order saved'",
            "resourcestring\t-\t'Pedido inválido %s'",
            "resourcestring\t-\t'Pedido salvo'",
        ])


class DfmTest(Fixtures):
    def test_list(self):
        out = self.ok("dfm", self.bpl)
        self.assertRegex(out, r"TFORDEREDIT  FOrderEdit: TFOrderEdit  \d+ bytes  4 events")
        self.assertRegex(out, r"TFGHOST  FGhost: TFGhost  \d+ bytes  1 events")

    def test_resources_are_parsed_once(self):
        loader = importlib.machinery.SourceFileLoader("bpl_xref_module", BPL_XREF)
        module = importlib.util.module_from_spec(importlib.util.spec_from_loader("bpl_xref_module", loader))
        loader.exec_module(module)
        img = module.Image(self.bpl)
        # pefile keeps the file mapped until close(), and Windows can't delete an open file.
        self.addCleanup(img.pe.close)
        calls, parse = [], img.pe.parse_data_directories
        img.pe.parse_data_directories = lambda *a, **k: (calls.append(1), parse(*a, **k))[1]
        first = img.form_resources()
        self.assertTrue(first)
        for _ in range(3):
            self.assertEqual(img.form_resources(), first)
        self.assertLessEqual(len(calls), 1)

    def test_text_keeps_cp1252_caption(self):
        out = self.ok("dfm", self.bpl, "TFORDEREDIT")
        self.assertIn("object FOrderEdit: TFOrderEdit", out)
        self.assertIn(f"  Caption = '{CAPTION}'", out)
        self.assertIn("  object BtnSave: TButton", out)

    def test_all_forms_as_text(self):
        out = self.ok("dfm", "--all", self.bpl)
        self.assertIn("object FOrderEdit: TFOrderEdit\n  Left = 8\n  Width = 320\n", out)
        self.assertIn("      Width = 50\n", out)
        self.assertIn("object FGhost: TFGhost", out)

    def test_no_geometry(self):
        out = self.ok("dfm", "--all", "--no-geometry", self.bpl)
        for prop in ("Left =", "Top =", "Width ="):
            self.assertNotIn(prop, out)
        self.assertIn(f"  Caption = '{CAPTION}'", out)
        self.assertIn("      Title = 'Customer'", out)
        self.assertIn("    OnClick = BtnSaveClick", out)

    def test_json(self):
        forms = json.loads(self.ok("dfm", "--json", "--no-geometry", self.bpl))
        self.assertEqual([f["resource"] for f in forms], ["TFGHOST", "TFORDEREDIT"])
        edit = forms[1]
        self.assertEqual((edit["name"], edit["class"], edit["kind"]), ("FOrderEdit", "TFOrderEdit", "object"))
        self.assertEqual(edit["props"]["Caption"], CAPTION)
        self.assertNotIn("Left", edit["props"])
        self.assertEqual(edit["props"]["Columns"], [{"index": None, "props": {"Title": "Customer"}}])
        self.assertEqual([(c["name"], c["props"]) for c in edit["children"]],
                         [("BtnSave", {"OnClick": "BtnSaveClick"}), ("BtnCancel", {"OnClick": "BtnCancelClick"})])
        one = json.loads(self.ok("dfm", "--json", self.bpl, "fghost"))
        self.assertEqual([f["name"] for f in one], ["FGhost"])

    def test_child_position_that_is_an_integer(self):
        def component(cls, name, flags, kind, position, children=b""):
            value = bytes([kind]) + struct.pack({2: "<b", 3: "<h", 4: "<i"}[kind], position)
            return bytes([0xF0 | flags]) + value + short_string(cls) + short_string(name) + b"\0" + children + b"\0"

        # Int8, Int16 and Int32, which are what TWriter writes there, after object, inherited and inline.
        children = b"".join([
            component("TA", "A", 2, 2, -1),
            component("TB", "B", 2, 2, -128),
            component("TC", "C", 3, 3, 128),
            component("TD", "D", 3, 3, -32768),
            component("TE", "E", 6, 4, 32768),
            component("TG", "G", 6, 4, -2147483648),
        ])
        path = os.path.join(self.tmp.name, "positions.bpl")
        build_forms(path, {"F": b"TPF0" + component("TF", "F", 2, 2, 0, children)})
        expected = ["object F: TF [0]",
                    "  object A: TA [-1]", "  end",
                    "  object B: TB [-128]", "  end",
                    "  inherited C: TC [128]", "  end",
                    "  inherited D: TD [-32768]", "  end",
                    "  inline E: TE [32768]", "  end",
                    "  inline G: TG [-2147483648]", "  end",
                    "end", ""]
        for args in (("--all",), ("TF",)):
            with self.subTest(args=args):
                self.assertEqual(self.ok("dfm", path, *args).split("\n"), expected)

    def test_events_in_a_package(self):
        out = self.ok("dfm", "--events", self.bpl)
        self.assertIn("TFORDEREDIT  BtnSave.OnClick = BtnSaveClick\n"
                      f"    0x{VA_SAVE:08x} @Uorders@TFOrderEdit@BtnSaveClick$qqrp14System@TObject", out)
        self.assertIn("TFORDEREDIT  BtnCancel.OnClick = BtnCancelClick\n"
                      f"    0x{VA_CANCEL:08x} TFOrderEdit.BtnCancelClick (published)", out)
        self.assertIn("TFORDEREDIT  FOrderEdit.OnShow = FormShow\n"
                      f"    0x{VA_SHOW:08x} TFBaseEdit.FormShow (published)", out)

    def test_events_without_exports(self):
        for path in (self.exe, self.bare):
            out = self.ok("dfm", "--events", path)
            self.assertIn(f"    0x{VA_SAVE:08x} TFOrderEdit.BtnSaveClick (published)", out)
            self.assertIn(f"    0x{VA_SHOW:08x} TFBaseEdit.FormShow (published)", out)

    def test_handler_of_an_imported_ancestor(self):
        out = self.ok("dfm", "--events", self.exe)
        self.assertIn("FOrderEdit.OnClose = FormClose\n    not in this file, TFBaseEdit inherits from "
                      "@Forms@TForm@ in vcl70.bpl, look for the method in its exports", out)

    def test_form_without_a_class(self):
        out = self.ok("dfm", "--events", self.exe)
        self.assertIn("FGhost.OnClick = GhostClick\n    no method with that name and no VMT for TFGhost", out)


class DfmHostileTest(unittest.TestCase):
    """Nothing that a file carries reaches the terminal as it is."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.path = os.path.join(cls.tmp.name, "hostile.bpl")
        cls.method, cls.sizes = build_hostile_forms(cls.path)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def shown(self, *args):
        """The output of `dfm`, which has only printable characters and line breaks."""
        env = dict(os.environ, PYTHONIOENCODING="utf-8")
        r = subprocess.run([sys.executable, BPL_XREF, "dfm", self.path, *args],
                           capture_output=True, env=env, timeout=60)
        self.assertEqual((r.returncode, r.stderr), (0, b""))
        out = r.stdout.replace(os.linesep.encode(), b"\n").decode("utf-8")
        self.assertEqual([c for c in out if c != "\n" and not c.isprintable()], [])
        return out

    def test_list(self):
        self.assertEqual(self.shown().split("\n"), [
            f"A{SAFE_WIDE}  {SAFE}: TOwner  {self.sizes[0]} bytes  4 events",
            f"B{SAFE_WIDE}  {self.sizes[1]} bytes  unreadable: invalid child position at byte 5",
            f"C{SAFE_WIDE}  C: {SAFE}  {self.sizes[2]} bytes  0 events",
            ""])

    def test_text(self):
        lines = [
            f"object {SAFE}: TOwner",
            f"  P{SAFE} = {SAFE}",
            f"  Short = {QUOTED}",
            f"  Ansi = {QUOTED_ANSI}",
            "  NaN = nan",
            "  Inf = -inf",
            "  Big = -9223372036854775808",
            f"  Long = {QUOTED}",
            f"  Utf8 = {QUOTED_WIDE}",
            f"  Wide = {QUOTED_WIDE}",
            f"  Set = [{SAFE}]",
            "  List = (",
            f"    {QUOTED}",
            f"    {SAFE})",
            "  Items = <",
            "    item",
            f"      Cap{SAFE} = {QUOTED}",
            f"      On{SAFE} = {SAFE_METHOD}",
            "    end>",
            f"  Data = {{{len(TERMINAL)} bytes of binary data}}",
            f"  OnShow = {SAFE_METHOD}",
            f"  OnClose = Gone{SAFE}",
            f"  inline {SAFE}: {SAFE}",
            f"    OnClick = {SAFE}",
            "  end",
            "end"]
        rest = [
            f"B{SAFE_WIDE}: unreadable: invalid child position at byte 5",
            f"object C: {SAFE}",
            "end",
            ""]
        for args in (("--all",), ("--all", "--no-geometry")):
            with self.subTest(args=args):
                self.assertEqual(self.shown(*args).split("\n"), lines + rest)
        # A form asked for by its class.
        self.assertEqual(self.shown("towner").split("\n"), lines + [""])

    def test_events(self):
        published = f"    0x{self.method:08x} TBase.{SAFE_METHOD} (published)"
        c1 = r"\x9b\x85"
        imported = (f"    not in this file, TBase inherits from @Forms@TForm{SAFE}{c1}@ in vcl{SAFE}{c1}.bpl, "
                    "look for the method in its exports")
        self.assertEqual(self.shown("--events").split("\n"), [
            f"A{SAFE_WIDE}  {SAFE}.Items[0].On{SAFE} = {SAFE_METHOD}",
            published,
            f"A{SAFE_WIDE}  {SAFE}.OnShow = {SAFE_METHOD}",
            published,
            f"A{SAFE_WIDE}  {SAFE}.OnClose = Gone{SAFE}",
            imported,
            f"A{SAFE_WIDE}  {SAFE}.OnClick = {SAFE}",
            f"    no method with that name and no VMT for {SAFE} in this file (the linker kept the form "
            "without its class, or the class is in a package)",
            f"B{SAFE_WIDE}: unreadable: invalid child position at byte 5",
            ""])

    def test_json(self):
        out = self.shown("--json")
        self.assertTrue(out.isascii())
        main, position, root = json.loads(out)
        self.assertEqual((root["name"], root["class"]), ("C", TERMINAL))
        self.assertEqual((main["props"]["NaN"], main["props"]["Inf"]), ("nan", "-inf"))
        self.assertEqual(position, {"resource": "B" + TERMINAL_WIDE, "error": "invalid child position at byte 5"})
        self.assertEqual((main["resource"], main["name"], main["class"]), ("A" + TERMINAL_WIDE, TERMINAL, "TOwner"))
        self.assertEqual(main["props"]["P" + TERMINAL], TERMINAL)
        self.assertEqual(main["props"]["Wide"], TERMINAL_WIDE)
        self.assertEqual(main["children"][0]["class"], TERMINAL)

    def test_a_child_position_of_another_type(self):
        narrow, wide = TERMINAL.encode("latin-1"), TERMINAL_WIDE.encode("utf-16-le")
        # Every other type of value that the reader takes. A string of type 6 is in the other package.
        positions = {
            "list": b"\x01\x06" + latin_short(TERMINAL) + b"\0",
            "extended": b"\x05" + bytes(10),
            "identifier": b"\x07" + latin_short(TERMINAL),
            "false": b"\x08",
            "true": b"\x09",
            "binary": b"\x0a" + sized(narrow),
            "set": b"\x0b" + latin_short(TERMINAL) + b"\0",
            "long string": b"\x0c" + sized(narrow),
            "nil": b"\x0d",
            "collection": b"\x0e\x01" + latin_short(TERMINAL) + b"\x06" + latin_short(TERMINAL) + b"\0\0",
            "single": b"\x0f" + struct.pack("<f", 2),
            "currency": b"\x10" + struct.pack("<q", 20000),
            "date": b"\x11" + struct.pack("<d", 2),
            "utf-16": b"\x12" + sized(wide, len(wide) // 2),
            "utf-8": b"\x14" + sized(TERMINAL_WIDE.encode("utf-8")),
            "double": b"\x15" + struct.pack("<d", 2),
        }
        names = sorted(positions, key=str.upper)
        forms = {name.upper(): b"TPF0\xf2" + positions[name] + short_string("TA") + short_string("A") + b"\0\0"
                 for name in names}
        path = os.path.join(self.tmp.name, "types.bpl")
        build_forms(path, forms)
        error = "invalid child position at byte 5"
        listed = [f"{name.upper()}  {len(forms[name.upper()])} bytes  unreadable: {error}" for name in names]
        printed = [f"{name.upper()}: unreadable: {error}" for name in names]
        env = dict(os.environ, PYTHONIOENCODING="utf-8")
        for args, expected in (((), listed), (("--all",), printed), (("--events",), printed)):
            with self.subTest(args=args):
                r = subprocess.run([sys.executable, BPL_XREF, "dfm", path, *args],
                                   capture_output=True, env=env, timeout=60)
                self.assertEqual((r.returncode, r.stderr), (0, b""))
                out = r.stdout.replace(os.linesep.encode(), b"\n").decode("utf-8")
                self.assertEqual(out.split("\n"), expected + [""])

    def test_an_export_name_with_terminal_sequences(self):
        # The names of the exports are read by pefile, which keeps only plain ones.
        text = Section(TEXT_RVA)
        method = text.put(b"\x55\x8b\xec\x5d\xc3")
        data = Section(DATA_RVA)
        data.u32(0)
        names = {"@U@TOwner@Run$qqrv": method, "@Z@TOwner@Run" + TERMINAL_WIDE + "$qqrv": method}
        table = exports(data, "a" + TERMINAL_WIDE + ".bpl", names)
        rsrc = resources({RT_RCDATA: {"F": b"TPF0" + dfm_object("TOwner", "F", [dfm_ident("OnRun", "Run")])}})
        path = os.path.join(self.tmp.name, "exports.bpl")
        write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                        (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                        (b".rsrc", RSRC_RVA, rsrc, 0x40000040)], {0: table, 2: (RSRC_RVA, len(rsrc))}, dll=True)
        env = dict(os.environ, PYTHONIOENCODING="utf-8")
        r = subprocess.run([sys.executable, BPL_XREF, "dfm", path, "--events"],
                           capture_output=True, env=env, timeout=60)
        self.assertEqual((r.returncode, r.stderr), (0, b""))
        lines = r.stdout.replace(os.linesep.encode(), b"\n").decode("utf-8").split("\n")
        self.assertEqual(lines, ["F  F.OnRun = Run", f"    0x{method:08x} @U@TOwner@Run$qqrv", ""])


class VmtTest(Fixtures):
    def test_list(self):
        for path in (self.bpl, self.bare):
            out = self.ok("vmt", path)
            self.assertIn(f"0x{self.at['helper']:08x} THelper < -  0 methods  0 fields", out)
            self.assertIn(f"0x{self.at['base']:08x} TFBaseEdit < TForm  1 methods  0 fields", out)
            self.assertIn(f"0x{self.at['edit']:08x} TFOrderEdit < TFBaseEdit  2 methods  2 fields", out)

    def test_class_with_methods_fields_and_ancestors(self):
        out = self.ok("vmt", self.exe, "tforderedit")
        self.assertIn(f"0x{self.at['edit']:08x} TFOrderEdit < TFBaseEdit < @Forms@TForm@ in vcl70.bpl", out)
        self.assertIn(f"  TFOrderEdit\n    0x{VA_SAVE:08x} BtnSaveClick\n    0x{VA_CANCEL:08x} BtnCancelClick\n"
                      "    +0x3a4 BtnSave: TButton\n    +0x3a8 Helper: THelper", out)
        self.assertIn(f"  TFBaseEdit\n    0x{VA_SHOW:08x} FormShow", out)

    def test_delphi_2009_layout(self):
        out = self.ok("vmt", self.unicode, "TFOrderEdit")
        self.assertIn(f"0x{self.at_unicode['edit']:08x} TFOrderEdit < TFBaseEdit < @Forms@TForm@ in vcl70.bpl", out)
        self.assertIn("    +0x3a4 BtnSave: TButton\n    +0x3a8 Helper: THelper", out)
        out = self.ok("dfm", "--events", self.unicode)
        self.assertIn(f"    0x{VA_SAVE:08x} TFOrderEdit.BtnSaveClick (published)", out)
        self.assertIn(f"    0x{VA_SHOW:08x} TFBaseEdit.FormShow (published)", out)

    def test_names_for_ghidra(self):
        self.assertEqual(self.ok("vmt", "--names", self.exe), "".join(
            f"0x{va:08x} {name}\n" for va, name in sorted([
                (VA_SAVE, "TFOrderEdit.BtnSaveClick"), (VA_SHOW, "TFBaseEdit.FormShow"),
                (VA_CANCEL, "TFOrderEdit.BtnCancelClick")])))
        self.assertEqual(self.ok("vmt", "--names", self.unicode, "tfbaseedit"), f"0x{VA_SHOW:08x} TFBaseEdit.FormShow\n")

    def test_unknown_class(self):
        for args in (("vmt", self.exe, "TNope"), ("vmt", "--names", self.exe, "TNope")):
            with self.subTest(args=args[:-2]):
                code, out, err = run(*args)
                self.assertEqual(code, 1)
                self.assertEqual(out, "")
                self.assertIn("no class with that name", err)


class MalformedTest(Fixtures):
    """Tables that point outside the file or at the wrong place are skipped, not a crash."""

    def copy(self, name, source):
        path = os.path.join(self.tmp.name, name)
        with open(source, "rb") as src, open(path, "wb") as dst:
            dst.write(src.read())
        return path

    def test_string_table_outside_the_file(self):
        def edit(pe, data):
            for rtype in pe.DIRECTORY_ENTRY_RESOURCE.entries:
                if rtype.id == RT_STRING:
                    for entry in rtype.directory.entries:
                        for lang in entry.directory.entries:
                            struct.pack_into("<I", data, lang.data.struct.get_file_offset(), 0x7FFFFFF0)

        path = self.copy("badtable.bpl", self.bpl)
        patch(path, edit)
        self.assertIn(f"ansi\t{LITERAL!r}", self.ok("strings", path))
        self.assertIn("(utf-16-le) at", self.ok("str", path, "Order saved"))
        self.assertIn("TFORDEREDIT", self.ok("dfm", path))

    def test_field_class_table_cut_by_the_end_of_the_file(self):
        def edit(pe, data):
            # vmtFieldTable is 0x38 bytes before the VMT. The field table starts
            # with the field count and then the pointer to the class table.
            field_table = struct.unpack_from("<I", data, pe.get_offset_from_rva(self.at["edit"] - 0x38 - IMAGE_BASE))[0]
            end = len(data) - 4
            struct.pack_into("<I", data, pe.get_offset_from_rva(field_table - IMAGE_BASE) + 2,
                             IMAGE_BASE + pe.get_rva_from_offset(end))
            struct.pack_into("<H", data, end, 3)

        path = self.copy("fieldtable.exe", self.exe)
        patch(path, edit)
        self.assertIn("    +0x3a4 BtnSave: ?\n    +0x3a8 Helper: ?", self.ok("vmt", path, "TFOrderEdit"))

    def test_parent_pointer_below_the_image_base(self):
        path = os.path.join(self.tmp.name, "lowparent.exe")
        at = build(path, with_exports=False, with_relocs=False, helper_parent=0x10)
        self.assertIn(f"0x{at['helper']:08x} THelper < -  0 methods  0 fields", self.ok("vmt", path))


if __name__ == "__main__":
    unittest.main()


class VcallTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            import capstone  # noqa: F401
        except ImportError:
            raise unittest.SkipTest("vcall needs the capstone module")
        cls.tmp = tempfile.TemporaryDirectory()
        cls.path = os.path.join(cls.tmp.name, "kennel.bpl")
        cls.addr = build_vcall(cls.path)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def resolve(self, site, path=None):
        code, out, err = run("vcall", path or self.path, f"{site:x}", "--json")
        self.assertEqual(code, 0, err)
        result = json.loads(out)[0]
        return result, {t[0] for t in result.get("targets", [])}

    def test_field_set_to_an_object_turned_into_an_interface_has_that_interface(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "kennel.bpl")
            addr = build_vcall(path, interface_field=True)
            result, targets = self.resolve(addr["holder"], path)
        self.assertIn(("interface", "IWidget"), {(a["kind"], a["type"]) for a in result["alternatives"]})
        self.assertNotIn(None, {a["type"] for a in result["alternatives"]})
        self.assertEqual(targets, {addr["widget_ping"]})

    def test_function_after_the_literals_of_another_is_found_by_its_caller(self):
        result, _ = self.resolve(self.addr["after_literal"])
        self.assertNotIn("error", result)
        self.assertTrue(result["table"])

    def test_constructor_gives_the_exact_class(self):
        result, targets = self.resolve(self.addr["ctor"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TDog"))
        self.assertEqual(targets, {self.addr["speak_d"]})

    def test_published_field_gives_its_type_and_the_subclasses(self):
        result, targets = self.resolve(self.addr["field"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TAnimal"))
        self.assertEqual(targets, {self.addr["speak_a"], self.addr["speak_d"]})

    def test_function_result_is_a_class_instance_of_unknown_type(self):
        result, targets = self.resolve(self.addr["unknown"])
        self.assertEqual((result["kind"], result["type"]), ("class", None))
        self.assertEqual(targets, {self.addr["speak_a"], self.addr["speak_d"], self.addr["drive_c"], self.addr["shop_get"]})

    def test_object_passed_as_self_narrows_the_type(self):
        result, targets = self.resolve(self.addr["self"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TDog"))
        self.assertEqual(targets, {self.addr["speak_d"]})

    def test_each_path_adds_its_class(self):
        result, targets = self.resolve(self.addr["choose"])
        self.assertEqual(sorted((a["type"], a["exact"]) for a in result["alternatives"]), [("TCar", True), ("TDog", True)])
        self.assertEqual(targets, {self.addr["speak_d"], self.addr["drive_c"]})

    def test_static_call_inside_an_if_does_not_narrow(self):
        result, targets = self.resolve(self.addr["guarded"])
        self.assertEqual((result["kind"], result["type"]), ("class", None))
        self.assertEqual(targets, {self.addr["speak_a"], self.addr["speak_d"], self.addr["drive_c"], self.addr["shop_get"]})

    def test_join_keeps_the_value_of_every_path(self):
        result, targets = self.resolve(self.addr["join"])
        self.assertEqual(sorted(str(a["type"]) for a in result["alternatives"]), ["None", "TAnimal"])
        self.assertEqual(targets, {self.addr["speak_a"], self.addr["speak_d"], self.addr["drive_c"], self.addr["shop_get"]})

    def test_global_variable_gets_the_class_of_the_methods_called_on_it(self):
        result, targets = self.resolve(self.addr["global"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TDog"))
        self.assertEqual(targets, {self.addr["speak_d"]})

    def test_imported_function_slot_is_not_a_global_variable(self):
        result, targets = self.resolve(self.addr["function"])
        self.assertIsNone(result["type"])
        self.assertEqual(targets, {self.addr["speak_a"], self.addr["speak_d"], self.addr["drive_c"], self.addr["shop_get"]})

    def test_function_result_gets_the_class_every_ret_gives_back(self):
        result, targets = self.resolve(self.addr["returned"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TDog"))
        self.assertEqual(targets, {self.addr["speak_d"]})

    def test_unpublished_field_gets_the_class_its_writes_store(self):
        result, targets = self.resolve(self.addr["written"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TDog"))
        self.assertEqual(targets, {self.addr["speak_d"]})

    def test_parameter_of_an_unnamed_function_comes_from_its_callers(self):
        result, targets = self.resolve(self.addr["callers"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TDog"))
        self.assertEqual(targets, {self.addr["speak_d"]})

    def test_function_whose_address_is_taken_keeps_its_parameter_unknown(self):
        result, _ = self.resolve(self.addr["pointed"])
        self.assertIsNone(result["type"])

    def test_local_written_by_a_nested_procedure(self):
        result, targets = self.resolve(self.addr["nested"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TDog"))
        self.assertEqual(targets, {self.addr["speak_d"]})

    def test_result_of_a_virtual_call_gets_what_its_methods_return(self):
        result, targets = self.resolve(self.addr["virtual"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TDog"))
        self.assertEqual(targets, {self.addr["speak_d"]})

    def test_element_of_an_array_gets_the_class_its_writes_store(self):
        result, targets = self.resolve(self.addr["element"])
        self.assertEqual((result["kind"], result["type"]), ("class", "TDog"))
        self.assertEqual(targets, {self.addr["speak_d"]})

    def check_inference_variants(self, site, inconclusive=False):
        for unknown in (False, True):
            with self.subTest(unknown=unknown), tempfile.TemporaryDirectory() as tmp:
                path = os.path.join(tmp, "kennel.bpl")
                addr = build_vcall(path, regression=True, unknown=unknown)
                result, targets = self.resolve(addr[site], path)
                if unknown or inconclusive:
                    self.assertTrue(any(a["type"] is None for a in result["alternatives"]))
                    self.assertEqual(targets, {addr["speak_a"], addr["speak_d"], addr["drive_c"], addr["shop_get"]})
                else:
                    self.assertEqual({a["type"] for a in result["alternatives"]}, {"TDog", "TCar"})
                    self.assertEqual(targets, {addr["speak_d"], addr["drive_c"]})

    def test_short_tail_jump_contributes_to_unnamed_function_parameters(self):
        self.check_inference_variants("callers")

    def test_nested_write_through_a_derived_frame_address_joins_the_result(self):
        self.check_inference_variants("nested")

    def test_virtual_result_includes_returns_with_a_different_epilogue(self):
        self.check_inference_variants("virtual")

    def test_array_element_includes_writes_with_a_constant_index(self):
        self.check_inference_variants("element")

    def test_fixed_array_write_must_fit_inside_all_four_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "kennel.bpl")
            addr = build_vcall(path, array_layout="out-of-bounds")
            result, targets = self.resolve(addr["element"], path)
        self.assertEqual(result["type"], "TDog")
        self.assertEqual(targets, {addr["speak_d"]})

    def test_field_of_a_larger_descendant_is_not_an_element_of_the_base_array(self):
        # TLargeKennel's own field at +0x18c starts where TKennel, which declares the array, ends.
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "kennel.bpl")
            addr = build_vcall(path, array_layout="descendant")
            result, targets = self.resolve(addr["element"], path)
        self.assertEqual(result["type"], "TDog")
        self.assertEqual(targets, {addr["speak_d"]})

    def test_write_through_an_object_of_unknown_class_joins_the_result(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "kennel.bpl")
            addr = build_vcall(path, foreign_write="object")
            result, targets = self.resolve(addr["element"], path)
        self.assertEqual({a["type"] for a in result["alternatives"]}, {"TDog", "TCar"})
        self.assertEqual(targets, {addr["speak_d"], addr["drive_c"]})

    def test_bit_mask_written_through_an_object_of_unknown_class_is_not_a_reference(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "kennel.bpl")
            addr = build_vcall(path, foreign_write="mask")
            result, targets = self.resolve(addr["element"], path)
        self.assertEqual(result["type"], "TDog")
        self.assertEqual(targets, {addr["speak_d"]})

    def test_array_without_the_size_of_its_class_stays_unbounded(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "kennel.bpl")
            addr = build_vcall(path, array_layout="unknown-size")
            result, targets = self.resolve(addr["element"], path)
        self.assertEqual({a["type"] for a in result["alternatives"]}, {"TDog", "TCar"})
        self.assertEqual(targets, {addr["speak_d"], addr["drive_c"]})

    def test_rejects_an_instruction_that_is_not_an_indirect_call(self):
        code, out, _ = run("vcall", self.path, f"{self.addr['not_indirect']:x}")
        self.assertEqual(code, 0)
        self.assertIn("not an indirect call", out)

    def test_text_output_lists_the_targets(self):
        code, out, err = run("vcall", self.path, f"{self.addr['field']:x}")
        self.assertEqual(code, 0, err)
        self.assertIn("static type TAnimal", out)
        self.assertIn("TDog (VMT, kennel.bpl) @Ukennel@TDog@Speak$qqrv", out)
        self.assertNotIn("TCar", out)

    def test_read_only_recursion_preserves_the_parent_local(self):
        for mode in ("register", "stack"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as tmp:
                path = os.path.join(tmp, "kennel.bpl")
                addr = build_vcall(path, recursive_nested=mode)
                result, targets = self.resolve(addr["nested"], path)
                self.assertEqual(result["type"], "TDog")
                self.assertEqual(targets, {addr["speak_d"]})

    def resolve_chain(self, mode):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "kennel.bpl")
            addr = build_vcall(path, nested_chain=mode)
            result, targets = self.resolve(addr["nested"], path)
        return result, targets, addr

    def test_frame_handed_to_a_sibling_brings_its_write(self):
        result, targets, addr = self.resolve_chain("sibling")
        self.assertEqual({a["type"] for a in result["alternatives"]}, {"TDog", "TCar"})
        self.assertEqual(targets, {addr["speak_d"], addr["drive_c"]})

    def test_frame_handed_to_a_sibling_that_only_reads_keeps_the_local(self):
        result, targets, addr = self.resolve_chain("sibling-read")
        self.assertEqual(result["type"], "TDog")
        self.assertEqual(targets, {addr["speak_d"]})

    def test_grandchild_reaching_the_local_two_links_up_brings_its_write(self):
        result, targets, addr = self.resolve_chain("grandchild")
        self.assertEqual({a["type"] for a in result["alternatives"]}, {"TDog", "TCar"})
        self.assertEqual(targets, {addr["speak_d"], addr["drive_c"]})

    def test_link_above_the_stack_parameters_brings_its_write(self):
        result, targets, addr = self.resolve_chain("stack-link")
        self.assertEqual({a["type"] for a in result["alternatives"]}, {"TDog", "TCar"})
        self.assertEqual(targets, {addr["speak_d"], addr["drive_c"]})

    def test_frame_the_caller_uses_from_eax_keeps_the_local_inconclusive(self):
        result, targets, addr = self.resolve_chain("returned")
        self.assertIsNone(result["type"])
        self.assertIn(addr["drive_c"], targets)

    def test_handler_path_through_nested_calls_that_leave_the_local_alone_keeps_it(self):
        result, targets, addr = self.resolve_chain("handler")
        self.assertEqual(result["type"], "TDog")
        self.assertEqual(targets, {addr["speak_d"]})

    def test_loop_of_nested_calls_that_leave_the_local_alone_keeps_it(self):
        result, targets, addr = self.resolve_chain("loop")
        self.assertEqual(result["type"], "TDog")
        self.assertEqual(targets, {addr["speak_d"]})

    def test_frame_stored_in_a_global_keeps_the_local_inconclusive(self):
        result, targets, addr = self.resolve_chain("escape")
        self.assertIsNone(result["type"])
        self.assertIn(addr["drive_c"], targets)

    def test_recursive_frame_write_or_escape_keeps_the_local_inconclusive(self):
        for mode in ("write", "escape"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as tmp:
                path = os.path.join(tmp, "kennel.bpl")
                addr = build_vcall(path, recursive_nested=mode)
                result, targets = self.resolve(addr["nested"], path)
                self.assertIsNone(result["type"])
                self.assertIn(addr["speak_d"], targets)
                self.assertIn(addr["drive_c"], targets)


class RecordTest(unittest.TestCase):
    """A record on the caller's stack, passed by reference to a routine that reads a field."""

    @classmethod
    def setUpClass(cls):
        try:
            import capstone  # noqa: F401
        except ImportError:
            raise unittest.SkipTest("vcall needs the capstone module")
        cls.tmp = tempfile.TemporaryDirectory()
        core = os.path.join(cls.tmp.name, "core.bpl")
        build_core(core)
        cls.results = {}
        for mode in RECORD_MODES:
            path = os.path.join(cls.tmp.name, f"{mode}.bpl")
            addr = build_record(path, mode)
            more = ("--with", core) if mode in RECORD_WITH_CORE else ()
            code, out, err = run("vcall", path, f"{addr['site']:x}", *more, "--json")
            result = json.loads(out)[0] if code == 0 else None
            cls.results[mode] = (code, err, result, {t[0] for t in (result or {}).get("targets", [])}, addr)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def assertKept(self, mode):
        code, err, result, targets, addr = self.results[mode]
        self.assertEqual(code, 0, err)
        self.assertEqual(result["type"], "TDog")
        self.assertEqual(targets, {addr["speak_d"]})

    def assertInconclusive(self, mode):
        code, err, result, targets, addr = self.results[mode]
        self.assertEqual(code, 0, err)
        self.assertIsNone(result["type"])
        self.assertIn(addr["drive_c"], targets)

    def test_field_of_a_record_passed_by_reference_comes_from_the_caller(self):
        self.assertKept("plain")

    def test_routine_that_only_reads_the_record_keeps_the_field(self):
        self.assertKept("reader")

    def test_routine_that_writes_the_field_leaves_it_inconclusive(self):
        self.assertInconclusive("writer")

    def test_routine_that_writes_another_field_keeps_the_field(self):
        self.assertKept("other-field")

    def test_fillchar_with_a_constant_count_writes_only_those_bytes(self):
        self.assertKept("fill-short")
        self.assertInconclusive("fill-long")

    def test_rep_movs_with_a_constant_count_writes_only_those_bytes(self):
        self.assertKept("movs-short")
        self.assertInconclusive("movs-long")

    def test_var_shortstring_parameter_writes_its_length_and_characters(self):
        self.assertKept("shortstring")

    def test_pointer_to_const_parameter_is_only_read(self):
        self.assertKept("const-pointer")

    def test_address_passed_to_a_routine_without_known_parameters_leaves_it_inconclusive(self):
        self.assertInconclusive("unknown")

    def test_address_stored_in_a_global_leaves_it_inconclusive(self):
        self.assertInconclusive("keeps")

    def test_address_kept_in_a_local_of_the_routine_is_followed_through_it(self):
        self.assertKept("kept")
        self.assertInconclusive("kept-writer")

    def test_address_passed_on_to_another_routine_is_followed_into_it(self):
        self.assertKept("passed-on")
        self.assertInconclusive("passed-on-writer")

    def test_constructor_takes_no_hidden_result_after_its_parameters(self):
        self.assertKept("constructor")

    def test_indirect_call_whose_targets_ignore_the_register_keeps_the_field(self):
        self.assertKept("indirect")

    def test_push_that_only_makes_room_for_a_local_does_not_use_the_register(self):
        self.assertKept("reserve")

    def test_import_is_read_in_the_package_that_exports_it(self):
        self.assertKept("export")
        self.assertInconclusive("export-writer")
        self.assertInconclusive("export-missing")

    def test_parameter_kept_in_a_local_still_comes_from_the_callers(self):
        self.assertKept("use-local")

    def test_prologue_loop_that_zeroes_locals_gives_ecx_back(self):
        self.assertKept("use-xchg")

    def test_local_read_after_a_try_block_still_comes_from_the_callers(self):
        self.assertKept("use-handler")

    def test_caller_that_reaches_the_function_through_a_tail_jump_counts(self):
        code, err, result, targets, addr = self.results["via-jump"]
        self.assertEqual(code, 0, err)
        self.assertEqual({a["type"] for a in result["alternatives"]}, {"TDog", "TCar"})
        self.assertEqual(targets, {addr["speak_d"], addr["drive_c"]})

    def test_two_addresses_handed_to_one_call_are_read_per_register(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "pair.bpl")
            addr = build_pair(path)
            # Both sites in one run share the flow of Caller, the first one reading the call first.
            code, out, err = run("vcall", path, f"{addr['site_a']:x}", f"{addr['site_b']:x}", "--json")
        self.assertEqual(code, 0, err)
        first, second = json.loads(out)
        self.assertEqual(first["type"], "TDog")
        self.assertEqual({t[0] for t in first["targets"]}, {addr["speak_d"]})
        self.assertIsNone(second["type"])
        self.assertIn(addr["drive_c"], {t[0] for t in second["targets"]})

    def test_class_method_gets_the_class_reference_in_eax(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "record.bpl")
            addr = build_record(path, "plain")
            for site, kind, typ in ((addr["site_param"], "class", "TCar"), (addr["site_class"], None, None)):
                code, out, err = run("vcall", path, f"{site:x}", "--json")
                self.assertEqual(code, 0, err)
                result = json.loads(out)[0]
                self.assertEqual((result["kind"], result["type"]), (kind, typ))


class FrameEscapeTest(unittest.TestCase):
    """A nested procedure that hands an address in its parent's frame where it can't be read."""

    @classmethod
    def setUpClass(cls):
        try:
            import capstone  # noqa: F401
        except ImportError:
            raise unittest.SkipTest("vcall needs the capstone module")

    def resolve(self, finalized, **mode):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "frame.bpl")
            addr = build_frame(path, finalized, **mode)
            code, out, err = run("vcall", path, f"{addr['site']:x}", "--json")
        self.assertEqual(code, 0, err)
        return json.loads(out)[0], addr

    def test_escape_stops_at_the_next_variable_the_compiler_finalizes(self):
        result, addr = self.resolve(True)
        self.assertEqual(result["type"], "TDog")
        self.assertEqual({t[0] for t in result["targets"]}, {addr["speak_d"]})

    def test_escape_without_a_finalized_variable_above_reaches_the_local(self):
        result, _ = self.resolve(False)
        self.assertIsNone(result["type"])

    def test_address_let_out_by_a_nested_procedure_can_be_written_by_a_later_call(self):
        result, _ = self.resolve(True, escaped=-4, rewrite=True)
        self.assertIsNone(result["type"])

    def test_later_call_leaves_alone_a_local_outside_what_the_nested_procedure_let_out(self):
        result, addr = self.resolve(True, rewrite=True)
        self.assertEqual(result["type"], "TDog")
        self.assertEqual({t[0] for t in result["targets"]}, {addr["speak_d"]})


class HelpersTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        loader = importlib.machinery.SourceFileLoader("bpl_xref_module", BPL_XREF)
        cls.module = importlib.util.module_from_spec(importlib.util.spec_from_loader("bpl_xref_module", loader))
        loader.exec_module(cls.module)

    def test_rtl_helper_with_register_arguments_takes_nothing_from_the_stack(self):
        self.assertEqual(self.module.stack_params("@System@@LStrToString$qqrv"), ([], False))

    def test_class_world_is_kept_for_the_same_images_only(self):
        class Fake:
            def __init__(self, classes):
                self._classes, self.calls = classes, 0

            def classes(self):
                self.calls += 1
                return self._classes

            def parent(self, vmt):
                return None, None

        first = Fake({0x10: "TFoo"})
        world = self.module.class_world([first])
        self.assertIs(self.module.class_world([first]), world)
        self.assertEqual(first.calls, 1)
        second = Fake({0x20: "TBar"})
        self.assertIn("TBar", self.module.class_world([second]))

    def test_unknown_rtl_helper_is_not_guessed(self):
        self.assertEqual(self.module.stack_params("@System@@LStrUnknown$qqrv"), (None, False))


class TablesTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            import capstone  # noqa: F401
        except ImportError:
            raise unittest.SkipTest("case needs the capstone module")
        cls.tmp = tempfile.TemporaryDirectory()
        cls.path = os.path.join(cls.tmp.name, "tables.bpl")
        cls.addr = build_tables(cls.path)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_enum_prints_each_value_with_its_name(self):
        code, out, err = run("enum", self.path, "tcolorish")
        self.assertEqual(code, 0, err)
        self.assertIn(f"0x{self.addr['color']:08x} TColorish (0..2)", out)
        self.assertIn("    0 clRed\n    1 clGreen\n    2 clBlue", out)

    def test_enum_subrange_names_its_base_type(self):
        code, out, err = run("enum", self.path, "TWarm")
        self.assertEqual(code, 0, err)
        self.assertIn("subrange of TColorish", out)

    def test_enum_fails_for_an_unknown_type(self):
        code, _, err = run("enum", self.path, "TMissing")
        self.assertEqual(code, 1)
        self.assertIn("no enumerated type", err)

    def test_case_groups_the_values_of_each_target(self):
        code, out, err = run("case", self.path, f"{self.addr['jmp_plain']:x}")
        self.assertEqual(code, 0, err)
        self.assertIn("case on eax (0..2)", out)
        self.assertIn("selector after dec eax", out)
        self.assertIn(f"    0, 2 -> 0x{self.addr['one']:08x}", out)
        self.assertIn(f"    1 -> 0x{self.addr['two']:08x}", out)
        self.assertIn(f"above 2 -> 0x{self.addr['default_plain']:08x} (default)", out)

    def test_case_reads_the_byte_table_first(self):
        path = os.path.join(self.tmp.name, "two-level.bpl")
        addr = build_tables(path, export_cases=True)
        code, out, err = run("case", path, f"{addr['jmp_two']:x}")
        self.assertEqual(code, 0, err)
        self.assertIn("case on eax (0..3)", out)
        self.assertIn("byte table", out)
        self.assertIn("selector after and eax, 0x7f", out)
        self.assertIn(f"    0, 3 -> 0x{self.addr['second']:08x}", out)
        self.assertIn(f"    1, 2 -> 0x{self.addr['first']:08x}", out)
        self.assertIn(f"above 3 -> 0x{self.addr['default_two']:08x} (default)", out)

    def test_selector_arithmetic_is_kept_when_the_function_doesnt_decode(self):
        # Without its prologue the function has no start, so the case is read from the bytes. The
        # nearest run starts at the cmp, and the runs from farther starts show the dec eax before it.
        path = os.path.join(self.tmp.name, "no-prologue.bpl")
        with open(self.path, "rb") as source:
            data = bytearray(source.read())
        off = pefile.PE(data=bytes(data)).get_offset_from_rva(self.addr["plain"] - IMAGE_BASE)
        data[off:off + 3] = b"\x90" * 3
        with open(path, "wb") as output:
            output.write(data)
        code, out, err = run("case", path, f"{self.addr['jmp_plain']:x}")
        self.assertEqual(code, 0, err)
        self.assertIn("case on eax (0..2)", out)
        self.assertIn("selector after dec eax (read from the bytes, since the function start or flow is unverified)", out)

    def test_selector_arithmetic_of_a_function_that_stops_decoding_is_confirmed(self):
        # The export anchors the flow even when a jmp ecx stops decoding after the case.
        path = os.path.join(self.tmp.name, "indirect.bpl")
        addr = build_tables(path, export_cases=True)
        with open(path, "rb") as source:
            data = bytearray(source.read())
        off = pefile.PE(data=bytes(data)).get_offset_from_rva(addr["one"] - IMAGE_BASE)
        data[off:off + 2] = b"\xff\xe1"
        with open(path, "wb") as output:
            output.write(data)
        code, out, err = run("case", path, f"{addr['jmp_plain']:x}")
        self.assertEqual(code, 0, err)
        self.assertIn("selector after dec eax\n", out)

    def test_case_does_not_trust_flow_from_a_prologue_inside_an_operand(self):
        for default in (b"\xc3", b"\xff\xe2"):                # ret or jmp edx
            with self.subTest(default=default.hex()):
                path = os.path.join(self.tmp.name, "fake-prologue.bpl")
                text, site, _ = case_with_embedded_prologue(default)
                write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020)], {}, dll=True)
                code, out, err = run("case", path, f"{site:x}")
                self.assertEqual(code, 0, err)
                self.assertIn("case on eax (0..1)", out)
                self.assertIn("the arithmetic on the selector before the cmp is unknown", out)
                self.assertNotIn("selector after dec eax", out)

    def test_case_does_not_trust_a_pointer_past_the_vmt_base(self):
        for relocated in (False, True):
            with self.subTest(relocated=relocated):
                path = os.path.join(self.tmp.name, "case-vmt-pointer.bpl")
                text, site, fake_start = case_with_embedded_prologue(b"\xff\xe2")
                data = Section(DATA_RVA)
                vmt(data, "TBefore")
                put_pointer = data.ptr if relocated else data.u32
                put_pointer(fake_start)
                vmt(data, "TAfter")
                reloc = relocations(sorted(text.relocs + data.relocs))
                write_pe(path, [(b".text", TEXT_RVA, bytes(text.buf), 0x60000020),
                                (b".data", DATA_RVA, bytes(data.buf), 0xC0000040),
                                (b".reloc", RELOC_RVA, reloc, 0x42000040)],
                         {5: (RELOC_RVA, len(reloc))}, dll=True)
                code, out, err = run("case", path, f"{site:x}")
                self.assertEqual(code, 0, err)
                self.assertIn("case on eax (0..1)", out)
                self.assertIn("the arithmetic on the selector before the cmp is unknown", out)
                self.assertNotIn("selector after dec eax", out)

    def test_selector_arithmetic_that_the_bytes_dont_settle_is_unknown(self):
        # Decoded from inside mov ecx, 0x48909090, its 0x48 reads as dec eax, and from the mov it doesn't.
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "unsure.bpl")
            addr = build_unsure(path)
            code, out, err = run("case", path, f"{addr['case']:x}")
        self.assertEqual(code, 0, err)
        self.assertIn("case on eax (0..1)", out)
        self.assertIn("the arithmetic on the selector before the cmp is unknown", out)
        self.assertNotIn("selector after", out)

    def test_case_rejects_an_address_that_is_not_a_table_jump(self):
        code, out, _ = run("case", self.path, f"{self.addr['plain']:x}")
        self.assertEqual(code, 0)
        self.assertIn("no jump", out)


class CompilerLayoutTest(unittest.TestCase):
    """build_audit(): code laid out the way Delphi compilers do, which the tool misread."""

    @classmethod
    def setUpClass(cls):
        try:
            import capstone  # noqa: F401
        except ImportError:
            raise unittest.SkipTest("vcall, case and fingerprint need the capstone module")
        cls.tmp = tempfile.TemporaryDirectory()
        cls.path = os.path.join(cls.tmp.name, "audit.bpl")
        cls.moved = os.path.join(cls.tmp.name, "moved.bpl")
        cls.addr = build_audit(cls.path)
        cls.moved_addr = build_audit(cls.moved, pad=0x50)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def ok(self, *args):
        code, out, err = run(*args)
        self.assertEqual(code, 0, err)
        return out

    def vcall(self, site):
        result = json.loads(self.ok("vcall", self.path, f"{self.addr[site]:x}", "--json"))[0]
        return result, {(t[0], t[2], t[3]) for t in result["targets"]}

    def test_interface_stub_that_calls_through_the_vmt_reaches_the_overrides(self):
        a = self.addr
        _, targets = self.vcall("site_slot0")
        self.assertIn((a["get_base"], "TBase", "interface, VMT +0x0 of TBase"), targets)
        self.assertIn((a["get_sub"], "TSub", "interface, VMT +0x0 of TBase"), targets)
        self.assertNotIn(a["stub_reg"], {t[0] for t in targets})
        # The stdcall stub jumps through the VMT instead of returning into it.
        _, targets = self.vcall("site_slot4")
        self.assertEqual({t[0] for t in targets if t[2].startswith("interface, VMT")}, {a["get_base"], a["get_sub"]})
        self.assertNotIn(a["stub_std"], {t[0] for t in targets})

    def test_slot_past_the_end_of_a_vmt_is_not_a_target(self):
        # TA + 0xC holds the published method of TBB and TBase + 0xC the vmtSelfPtr of TSub.
        _, targets = self.vcall("site_slotc")
        self.assertEqual({t for t in targets if t[2] == "VMT"}, set())

    def test_slot_past_the_end_of_an_interface_table_is_not_a_target(self):
        # The first table of TTwo has three methods, so +0xC of it is the first of the next table.
        _, targets = self.vcall("site_slotc")
        self.assertEqual({t[0] for t in targets if t[2] == "interface"}, {self.addr["fourth_b"]})

    def test_slot_of_a_table_whose_end_is_unknown_says_so(self):
        # Every target comes from a table whose end is known or carries that it isn't, and the
        # method table of an interface bounds the VMT before it.
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "open.bpl")
            addr = build_unsure(path)
            code, out, err = run("vcall", path, f"{addr['site']:x}", "--json")
        self.assertEqual(code, 0, err)
        targets = {t[0]: t[3] for t in json.loads(out)[0]["targets"]}
        self.assertEqual(targets, {addr["beyond"]: "interface stub, end of the table unknown"})

    def test_block_a_function_jumps_into_is_part_of_it(self):
        # A relocated pointer to the block says nothing about where a function starts.
        out = self.ok("str", self.path, "Internal block literal")
        self.assertIn(f"function 0x{self.addr['outer']:08x}", out)

    def test_depth_tells_a_repeated_call_from_a_call_to_another_function(self):
        other = os.path.join(self.tmp.name, "third-b.bpl")
        addr = build_audit(other, third_call="b")
        hashes = [self.ok("fingerprint", "--depth", "1", path, f"{where:x}").split()[0]
                  for path, where in ((self.path, self.addr["calls_three"]), (other, addr["calls_three"]))]
        self.assertNotEqual(hashes[0], hashes[1])

    def test_writes_through_objects_of_unknown_class_alone_leave_the_field_open(self):
        result, _ = self.vcall("site_field40")
        self.assertIsNone(result["type"])
        self.assertIn("only writes through objects of unknown class", " ".join(result["steps"]))

    def test_a_constructor_writes_a_field_of_its_own_class(self):
        # TOther.Create stores a TA at +0x48 of a TOther, which isn't a THost.
        result, targets = self.vcall("site_field48")
        self.assertEqual(result["type"], "TSub")
        self.assertEqual({t[0] for t in targets}, {self.addr["get_sub"]})

    def test_field_passed_as_an_out_parameter_after_intfclear_leaves_it_open(self):
        result, _ = self.vcall("site_field4c")
        self.assertIsNone(result["type"])
        self.assertIn("goes to a routine that can write it", " ".join(result["steps"]))

    def test_case_after_the_jump_table_of_another_reads_its_own_cmp(self):
        out = self.ok("case", self.path, f"{self.addr['jmp_inner']:x}")
        self.assertIn("case on eax (0..28)", out)
        self.assertIn(f"above 28 -> 0x{self.addr['inner_default']:08x} (default)", out)

    def test_depth_keeps_the_hash_when_a_callee_has_no_prologue(self):
        hashes = [self.ok("fingerprint", "--depth", "1", path, f"{addr['caller']:x}").split()[0]
                  for path, addr in ((self.path, self.addr), (self.moved, self.moved_addr))]
        self.assertNotEqual(self.addr["caller"], self.moved_addr["caller"])
        self.assertRegex(hashes[0], r"^[0-9a-f]{64}$")
        self.assertEqual(hashes[0], hashes[1])

    def test_reference_in_a_function_without_prologue_names_that_function(self):
        out = self.ok("str", self.path, "Audit literal")
        self.assertIn(f"function 0x{self.addr['loads_literal']:08x}", out)

    def test_conditional_and_short_jumps_are_references(self):
        out = self.ok("calls", self.path, f"{self.addr['after_je']:x}", f"{self.addr['after_jne']:x}")
        self.assertIn(f"    je 0x{self.addr['branchy'] + 5:08x}", out)
        self.assertIn(f"    jne 0x{self.addr['after_je'] + 2:08x}", out)

    def test_jump_bytes_inside_another_instruction_are_not_a_reference(self):
        # FakeJump's mov eax, 0x274 holds 74 02, which would be je to the pop ebp after it.
        out = self.ok("calls", self.path, f"{self.addr['after_fake_jump']:x}")
        self.assertIn("no references", out)
        self.assertNotIn("je", out)

    def test_str_and_calls_work_without_capstone(self):
        # Nothing is decoded, so the function of a reference is the nearest prologue, unchecked,
        # and a conditional jump is kept as one that couldn't be checked.
        blocked = os.path.join(self.tmp.name, "nocapstone", "capstone")
        os.makedirs(blocked, exist_ok=True)
        with open(os.path.join(blocked, "__init__.py"), "w") as module:
            module.write("raise ImportError('capstone is blocked for this test')\n")
        env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONPATH=os.path.dirname(blocked))

        def run_blocked(*args):
            r = subprocess.run([sys.executable, BPL_XREF, *args], capture_output=True, env=env, timeout=60)
            self.assertEqual(r.returncode, 0, r.stderr.decode("utf-8"))
            return r.stdout.decode("utf-8").replace("\r\n", "\n")

        self.assertIn("nearest prologue 0x", run_blocked("str", self.path, "Audit literal"))
        out = run_blocked("calls", self.path, f"{self.addr['after_je']:x}")
        self.assertIn(f"    je? 0x{self.addr['branchy'] + 5:08x}", out)
        self.assertIn("without capstone", out)

    def test_strings_without_a_header_and_with_control_characters(self):
        lines = self.ok("strings", self.path).splitlines()
        for line in ("pwidechar\t'Software\\\\Audit\\\\Key'", "pchar\t'kernel32.dll'", "ansi\t'\\x07'"):
            self.assertIn(line, lines)
        # A class name is a ShortString, and BSS has no bytes in the file to read text from.
        self.assertNotIn(LONG_CLASS, "\n".join(lines))
        self.assertNotIn("This program", "\n".join(lines))

    def test_str_finds_a_fragment_of_a_literal_without_a_header(self):
        out = self.ok("str", self.path, "Audit\\Key")
        self.assertIn("'Audit\\\\Key' in 'Software\\\\Audit\\\\Key'", out)
        self.assertIn("    ref 0x", out)

    def test_event_that_does_not_start_with_on(self):
        out = self.ok("dfm", "--events", self.path)
        self.assertIn(f"TFAUDIT  Orders.BeforePost = OrdersBeforePost\n    0x{self.addr['before_post']:08x} "
                      "TFAudit.OrdersBeforePost (published)", out)
        self.assertNotIn("IndexType", out)
        self.assertNotIn("DataSet", out)

    def test_enumeration_declared_inside_a_class(self):
        for name in ("TKind", "towner.tkind"):
            with self.subTest(name=name):
                self.assertIn(f"0x{self.addr['kind']:08x} TOwner.TKind (0..1)\n    0 kFirst\n    1 kSecond",
                              self.ok("enum", self.path, name))

    def test_value_set_by_another_routine_is_not_narrowed(self):
        # A nested procedure that reads a local of its caller gets values whose origin is an
        # instruction of the caller, which the flow of the procedure doesn't hold.
        loader = importlib.machinery.SourceFileLoader("bpl_xref_layout", BPL_XREF)
        module = importlib.util.module_from_spec(importlib.util.spec_from_loader("bpl_xref_layout", loader))
        loader.exec_module(module)
        img = module.Image(self.path)
        # pefile keeps the file mapped until close(), and Windows can't delete an open file.
        self.addCleanup(img.pe.close)
        flow = module.function_flow(img, self.addr["caller"], self.addr["caller"])
        self.assertNotIsInstance(flow, str)
        self.assertFalse(flow.once(("def", self.addr["branchy"])))


class FingerprintTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            import capstone  # noqa: F401
        except ImportError:
            raise unittest.SkipTest("fingerprint needs the capstone module")
        cls.tmp = tempfile.TemporaryDirectory()
        cls.paths = {name: os.path.join(cls.tmp.name, f"{name}.bpl") for name in ("base", "moved", "changed")}
        cls.addr = {"base": build_tables(cls.paths["base"]),
                    "moved": build_tables(cls.paths["moved"], pad=0x50),
                    "changed": build_tables(cls.paths["changed"], step=b"\x40")}   # inc eax

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def hash_of(self, name, key):
        code, out, err = run("fingerprint", self.paths[name], f"{self.addr[name][key]:x}")
        self.assertEqual(code, 0, err)
        self.assertRegex(out, r"^[0-9a-f]{64}  0x")
        return out.split()[0]

    def test_moving_the_code_keeps_the_hash(self):
        self.assertNotEqual(self.addr["base"]["plain"], self.addr["moved"]["plain"])
        self.assertEqual(self.hash_of("base", "plain"), self.hash_of("moved", "plain"))
        self.assertEqual(self.hash_of("base", "two_level"), self.hash_of("moved", "two_level"))

    def test_changing_an_instruction_changes_the_hash(self):
        self.assertNotEqual(self.hash_of("base", "plain"), self.hash_of("changed", "plain"))

    def test_different_functions_have_different_hashes(self):
        self.assertNotEqual(self.hash_of("base", "plain"), self.hash_of("base", "two_level"))

    def test_rejects_an_address_that_does_not_start_a_function(self):
        code, out, _ = run("fingerprint", self.paths["base"], f"{self.addr['base']['plain'] + 3:x}")
        self.assertEqual(code, 0)
        self.assertNotRegex(out, r"^[0-9a-f]{64}")
