"""Tests for bin/nsis-script.

OfficialBuilds reads trimmed copies of installers that the official compilers of
NSIS 3.13 and 3.0 built from fixtures/nsis/fixture.nsi, and compares what the tool
prints with what each line of that script asks for. fixtures/nsis/README.md says how
they were made.

The other tests build installers here, with the first header and a script header with
the block table, the entries and a Unicode string table, in each layout the tool reads.
They reach what no official compiler writes, such as damaged headers and the opcodes
that makensis never emits. Run with `python3 -m unittest discover -s tests`.
"""
import contextlib
import hashlib
import importlib.machinery
import importlib.util
import io
import itertools
import json
import lzma
import os
import struct
import subprocess
import sys
import tempfile
import threading
import tracemalloc
import unittest
import unittest.mock
import zlib

from tools import python_tool

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
TOOL = python_tool("nsis-script")
MAGIC = b"\xef\xbe\xad\xdeNullsoftInst"
COMMON_HEADER = 300
TEMP = "\x03肙"  # $TEMP as NSIS stores it, code 3 and the number 25 split in 7-bit runs
EXTRACT, DELETE, CREATE_DIR, EXEC, RET, WRITE_REG, DELETE_REG, SLEEP = 20, 21, 11, 41, 1, 51, 50, 7
EXEC_SHELL = 40


def table(strings):
    out = "\0".encode("utf-16-le")
    offsets = {}
    position = 1
    for text in strings:
        offsets[text] = position
        encoded = text.encode("utf-16-le", "surrogatepass") + b"\0\0"
        out += encoded
        position += len(encoded) // 2
    return out, offsets


def common_header(blocks, langtable_size=0):
    """The fields before the first block, with every callback unset."""
    common = struct.pack("<I", 0) + b"".join(struct.pack("<II", *block) for block in blocks)
    common = common.ljust(100, b"\0") + struct.pack("<II10i", langtable_size, 0, *[-1] * 10)
    return common.ljust(COMMON_HEADER, b"\0")


def header(entries, ansi=False):
    """entries holds an opcode and up to six parameters, where strings go in the table."""
    strings = [item for entry in entries for item in entry[1:] if isinstance(item, str)]
    raw_table, offsets = table(strings)
    if ansi:
        raw_table = b"x" + raw_table
    packed = b""
    for entry in entries:
        fields = [entry[0]] + [offsets[item] if isinstance(item, str) else item for item in entry[1:]]
        packed += struct.pack("<7i", *(fields + [0] * (7 - len(fields))))
    top = COMMON_HEADER
    blocks = [(top, 0), (top, 0), (top, len(entries)), (top + len(packed), 0), (top + len(packed) + len(raw_table), 0), (0, 0), (0, 0), (0, 0)]
    return common_header(blocks) + packed + raw_table


def lang(index):
    """A language string inside a text, $(name) in the script: code 1 and its index in 7-bit runs."""
    return "\x01" + chr(0x8080 | (index & 0x7F) | (index >> 7) << 8)


def language_header(entries, tables):
    """A header whose language tables, one (LANGID, [string]) per language, give the text of each
    language string. The size of a table sits at offset 100, after the block table and the fields
    of InstallDirRegKey and the colors."""
    strings = [item for entry in entries for item in entry[1:] if isinstance(item, str)]
    strings += [text for _, texts in tables for text in texts if isinstance(text, str)]
    raw_table, offsets = table(strings)
    top = COMMON_HEADER
    packed = b""
    for entry in entries:
        fields = [entry[0]] + [offsets[item] if isinstance(item, str) else item for item in entry[1:]]
        packed += struct.pack("<7i", *(fields + [0] * (7 - len(fields))))
    size = 10 + 4 * max(len(texts) for _, texts in tables)
    languages = b"".join(struct.pack("<Hii", langid, 0, 0) + b"".join(
        struct.pack("<i", offsets[text] if isinstance(text, str) else text) for text in texts) for langid, texts in tables)
    strings_at = top + len(packed)
    blocks = [(top, 0), (top, 0), (top, len(entries)), (strings_at, 0), (strings_at + len(raw_table), len(tables)),
              (0, 0), (0, 0), (0, 0)]
    return common_header(blocks, size) + packed + raw_table + languages


def lzma_data(data, dictionary=1 << 20):
    props = bytes([0x5D]) + struct.pack("<I", dictionary)
    return props + lzma.compress(data, format=lzma.FORMAT_RAW, filters=[
        {"id": lzma.FILTER_LZMA1, "lc": 3, "lp": 0, "pb": 2, "dict_size": dictionary}])


def deflate_data(data):
    compressor = zlib.compressobj(9, zlib.DEFLATED, -15)
    return compressor.compress(data) + compressor.flush()


def stored_deflate(data, first):
    """Deflate without compression, in blocks as long as they can be after one of a given size."""
    cuts = [0, *range(first, len(data), 0xFFFF), len(data)]
    return b"".join(struct.pack("<BHH", end == len(data), end - at, end - at ^ 0xFFFF) + data[at:end]
                    for at, end in zip(cuts, cuts[1:]))


# What only the code of an installer with each method has.
METHOD_MARKS = {"lzma": struct.pack("<II", 1846, 3692), "bzip2": struct.pack("<I", 900000),
                "deflate": struct.pack("<29H", 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99,
                                       115, 131, 163, 195, 227, 258)}


LOGS = "settings logging to %d".encode("utf-16-le")


def marks(method="lzma", solid=False, encoding="utf-16-le", section=0, extra=b""):
    """What the tool looks for in the code of an installer."""
    texts = ["verifying installer: %d%%", "unpacking data: %d%%"][:1 + solid]
    found = METHOD_MARKS[method] + b"\0".join(text.encode(encoding) for text in texts)
    if section:
        # imul eax, eax, section, between others that don't tell the size of a section. The last one is of a value in memory.
        for operation, number in ((0xC0, 24), (0xC0, section), (0xC0, 0x1FFFF), (0x05, 0xFFFF)):
            found += struct.pack("<BBI", 0x69, operation, number)
    return found + extra


def code(*args, **options):
    """A program with these marks and nothing else in its code."""
    return standard(marks(*args, **options))


def installer(block, layout, stub=None):
    size = len(block)
    whole = struct.pack("<I", size) + block
    if layout == "stored":
        body, own = whole, code()
    elif layout == "solid":
        body, own = lzma_data(whole), code(solid=True)
    elif layout == "solid-looks-flagged":
        # Dictionary of 8 MiB, the default, whose props read as 0x8000005d.
        body, own = lzma_data(whole, 1 << 23), code(solid=True)
    elif layout == "solid-deflate":
        body, own = deflate_data(whole), code("deflate", True)
    else:
        packed = lzma_data(block) if layout == "lzma" else deflate_data(block)
        body, own = struct.pack("<I", 0x80000000 | len(packed)) + packed, code(layout)
    return framed(body, size, stub or own)


def framed(body, size, stub):
    """The first header and the data that follows it, after a stub of a multiple of 512 bytes."""
    first = struct.pack("<I", 2) + MAGIC + struct.pack("<II", size, len(body) + 28)
    return stub + first + body


# Where the headers of the programs below are, and what they have from there: 24 bytes, an optional header of 224 bytes and
# then the table of sections, with 40 bytes for each one.
PE_AT, OPTIONAL = 64, 224
# The sections of a program that makensis of Visual C++ writes.
NAMES = (b".text", b".rdata", b".data", b".ndata", b".rsrc")


def align(value, alignment):
    return (value + alignment - 1) // alignment * alignment


def headers(data, at, count, magic=0x10B):
    """Writes the headers of a program of 32 bits, without its sections."""
    data[:2] = b"MZ"
    struct.pack_into("<I", data, 0x3C, at)
    # The time in the headers reads as imul eax, eax, 65535, which isn't code.
    struct.pack_into("<4sHHI8x3H", data, at, b"PE\0\0", 0x14C, count, 0xFFFFC069, OPTIONAL, 2, magic)
    # The alignments of the sections in memory and in the file, and the number of directories.
    struct.pack_into("<II", data, at + 56, 0x1000, 0x200)
    struct.pack_into("<I", data, at + 116, 16)


def section(data, at, index, name, loaded, address, raw, offset):
    """Writes an entry of the table of sections of the headers at an offset. Only the first section runs."""
    flags = 0x40000040 if index else 0x60000020
    struct.pack_into("<8s4I12xI", data, at + 24 + OPTIONAL + 40 * index, name, loaded, address, raw, offset, flags)


def program(*sections, magic=0x10B):
    """A program with these sections, one after the other in memory. Each one has a name, what it takes in memory and, if
    any, the rest of it in the file. A size in memory is at least a byte."""
    start = align(PE_AT + 24 + OPTIONAL + 40 * len(sections), 0x200)
    data, address = bytearray(start), 0x1000
    headers(data, PE_AT, len(sections), magic)
    for index, (name, loaded, *rest) in enumerate(sections):
        content = b"".join([loaded, *rest])
        raw, size = align(len(content), 0x200), max(len(loaded), 1)
        section(data, PE_AT, index, name, size, address, raw, len(data))
        data += content.ljust(raw, b"\0")
        address += align(size, 0x1000)
    return bytes(data)


def standard(text=b"", rdata=b"", data=b"", rsrc=b""):
    """A program laid out as the NSIS compiler writes it, with these in its sections of code and of resources."""
    return program(*zip(NAMES, (text, rdata, data, b"", rsrc)))


# How much of what comes before the first header the tool looks at.
LOOKED_AT = 1 << 24


def long_program(at=PE_AT, lengths=(0x200, 0x200, 0x200), length=LOOKED_AT + 0x800):
    """A program of `length` bytes with its headers at an offset and its three sections of code one after the other from 512,
    each with its length. It is of a build with NSIS_CONFIG_LOG, and each section has a mark that tells how to read the
    installer."""
    sections = [(b".text", METHOD_MARKS["lzma"]), (b".rdata", b"\0".join(
        text.encode("utf-16-le") for text in ("verifying installer: %d%%", "unpacking data: %d%%"))), (b".data", LOGS)]
    data = bytearray(length)
    headers(data, at, len(NAMES))
    if at != PE_AT:
        # The time in the headers would be a number outside them and the code.
        struct.pack_into("<I", data, at + 8, 0)
    offset, address = 0x200, 0x1000
    for index, ((name, content), raw) in enumerate(zip(sections, lengths)):
        section(data, at, index, name, max(len(content), raw), address, raw, offset)
        data[offset:offset + len(content)] = content[:max(length - offset, 0)]
        offset, address = offset + raw, address + align(max(len(content), raw), 0x1000)
    for index in (3, 4):
        section(data, at, index, NAMES[index], 1, address, 0, 0)
        address += 0x1000
    return bytes(data[:length])


def signed(value):
    """A 32-bit parameter such as a root key, as the signed field of an entry."""
    return value - (1 << 32) if value >= 1 << 31 else value


REG_SZ = 1
ACTIONS = [(CREATE_DIR, TEMP), (EXTRACT, 0, "keygen.exe"), (EXEC, TEMP + "\\keygen.exe"), (DELETE, TEMP + "\\keygen.exe"),
           (WRITE_REG, -0x7FFFFFFF, "Software\\Run", "Start", "evil.exe", REG_SZ, REG_SZ), (SLEEP, 5), (RET,)]


def load_tool():
    loader = importlib.machinery.SourceFileLoader("nsis_script", TOOL)
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader("nsis_script", loader))
    loader.exec_module(module)
    return module


class ToolCase(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)

    def run_tool(self, data, *args):
        path = os.path.join(self.folder.name, "setup.exe")
        with open(path, "wb") as output:
            output.write(data)
        env = dict(os.environ, PYTHONIOENCODING="utf-8")
        result = subprocess.run([sys.executable, TOOL, path, *args], capture_output=True, env=env, timeout=60)
        return result.returncode, result.stdout.decode("utf-8").replace("\r\n", "\n"), result.stderr.decode("utf-8")


class Layouts(ToolCase):
    LAYOUTS = ("stored", "solid", "solid-looks-flagged", "solid-deflate", "lzma", "deflate")
    UNKNOWN = "the code of this installer is packed or isn't the usual one"

    def test_each_way_of_storing_the_header(self):
        block = header(ACTIONS)
        for layout in self.LAYOUTS:
            with self.subTest(layout=layout):
                status, out, err = self.run_tool(installer(block, layout))
                self.assertEqual(status, 0, err)
                self.assertIn("Exec\t$TEMP\\keygen.exe", out)

    def test_code_that_does_not_tell_the_layout_gives_an_unchecked_script(self):
        block = header(ACTIONS)
        stubs = {"no code": b"MZ" + bytes(510), "no text": program((b".text", METHOD_MARKS["lzma"])),
                 "packed": program((b"UPX0", b""), (b"UPX1", b"packed")),
                 "two methods": code(extra=METHOD_MARKS["deflate"]), "bzip2 too": code(extra=METHOD_MARKS["bzip2"])}
        for name, stub in stubs.items():
            for layout in self.LAYOUTS:
                with self.subTest(name, layout=layout):
                    status, out, err = self.run_tool(installer(block, layout, stub))
                    self.assertEqual(status, 2)
                    self.assertIn("Exec\t$TEMP\\keygen.exe", out)
                    self.assertIn(self.UNKNOWN, err)

    def test_the_first_header_can_be_far_into_the_file(self):
        # The file is looked at in pieces of 1 MiB that start after its first 512 bytes.
        own = code()
        for place in (1 << 20, (1 << 20) + 512, (1 << 20) + 1024, (2 << 20) + 1024):
            with self.subTest(place=place):
                status, out, err = self.run_tool(installer(header(ACTIONS), "lzma", own.ljust(place, b"\0")))
                self.assertEqual((status, err), (0, ""))
                self.assertIn("Exec\t$TEMP\\keygen.exe", out)

    def logging_installer(self):
        """An installer of a build with NSIS_CONFIG_LOG, with its header and without its program."""
        # Opcode 63 is LogText in such a build, and another instruction without what says that it is one.
        block = header([(63, "a message"), (RET,)])
        return lzma_data(struct.pack("<I", len(block)) + block), len(block)

    def assert_read(self, data, expected="LogText"):
        status, out, err = self.run_tool(data)
        self.assertEqual((status, err), (0, ""))
        self.assertIn(f"1\t{expected}\n", out)

    def assert_refused(self, data, reason):
        status, out, err = self.run_tool(data)
        self.assertEqual((status, out), (2, ""), err)
        self.assertIn(reason, err)

    OUTSIDE = "isn't all before its data and in the first 16777216 bytes of the file"
    ODD = "isn't laid out as the NSIS compiler writes it"
    STRAY = "has outside its code what tells how the installer reads itself"

    def test_code_that_is_not_all_in_what_is_looked_at_is_refused(self):
        body, size = self.logging_installer()
        table = 24 + OPTIONAL + 5 * 40
        # Only the code has to be in what is looked at, so the resources can go on past it.
        large = bytearray(long_program())
        section(large, PE_AT, 4, b".rsrc", 0x1000, 0x5000, 0x400, LOOKED_AT - 0x200)
        accepted = {
            "resources that go past the limit": bytes(large),
            "sections and far data": long_program(length=LOOKED_AT + (1 << 20)),
            "a section that ends at the limit": long_program(lengths=(0x200, 0x200, LOOKED_AT - 0x600)),
            "a table that ends at the limit": long_program(at=LOOKED_AT - table),
        }
        # Each section of code ends a sector past the limit, and the ones after it further.
        refused = {name: long_program(lengths=(*(0x200,) * index, LOOKED_AT - 0x200 * index, *(0x200,) * (2 - index)))
                   for index, name in enumerate((".text", ".rdata", ".data"))}
        refused["a table that the limit cuts"] = long_program(at=LOOKED_AT - table + 8)
        refused["headers that the limit cuts"] = long_program(at=LOOKED_AT - 10)
        refused["headers that the limit cuts before their count"] = long_program(at=LOOKED_AT - 5)
        refused["headers after the limit"] = long_program(at=LOOKED_AT + 64)
        for name, program_ in accepted.items():
            with self.subTest(case=name):
                self.assert_read(framed(body, size, program_))
        for name, program_ in refused.items():
            with self.subTest(case=name):
                self.assert_refused(framed(body, size, program_), self.OUTSIDE)

    def test_variables_past_what_is_looked_at_are_refused(self):
        body, size = self.logging_installer()
        own = standard(METHOD_MARKS["lzma"], marks(solid=True), LOGS)
        # The variables, in the fourth section, say that they have a sector in the file after the program.
        stub = bytearray(own)
        section(stub, PE_AT, 3, b".ndata", 1, 0x4000, 0x200, len(own))
        past = framed(body, size, bytes(stub))
        self.assert_refused(past, self.OUTSIDE)
        self.assert_read(framed(body, size, bytes(stub) + bytes(0x200)))

    def test_no_more_sections_than_the_longest_layout_has_are_looked_at(self):
        tool = load_tool()
        stub = program(*[(b".ndata", b"")] * 1000)
        with unittest.mock.patch.object(tool.struct, "unpack_from", wraps=struct.unpack_from) as read:
            self.assertIsNone(tool.program_parts(stub)[2])
        self.assertEqual(read.call_count, 8)

    def test_code_after_the_data_is_refused(self):
        # Windows loads a section from wherever the table says, so one that starts after the data is code as any other.
        body, size = self.logging_installer()
        for name, length in (("a short program", 0x800), ("a program that ends at the limit", LOOKED_AT)):
            stub = bytearray(long_program(length=length))
            after = align(len(framed(body, size, bytes(stub))), 0x200)
            data = stub[0x600:0x800]
            stub[0x600:0x800] = bytes(0x200)
            section(stub, PE_AT, 2, b".data", len(LOGS), 0x3000, 0x200, after)
            file = framed(body, size, bytes(stub))
            with self.subTest(name):
                self.assert_refused(file.ljust(after, b"\0") + data, self.OUTSIDE)
        # A section with nothing in the file has nothing to be read, wherever it says it is.
        stub = bytearray(long_program(length=0x800))
        stub[0x600:0x800] = bytes(0x200)
        section(stub, PE_AT, 2, b".data", 0x1000, 0x3000, 0, LOOKED_AT + 0x1000)
        self.assert_read(framed(body, size, bytes(stub)), "SectionSet")

    def test_the_sections_are_read_as_windows_maps_them(self):
        body, size = self.logging_installer()
        text, texts = METHOD_MARKS["lzma"], marks(solid=True)
        # The whole page is mapped, so what the file has after the size in memory is there too.
        longer = bytearray(standard(text, texts, bytes(0x200)))
        longer[-0x200 + 16:-0x200 + 16 + len(LOGS)] = LOGS
        section(longer, PE_AT, 2, b".data", 1, 0x3000, 0x200, len(longer) - 0x200)
        stubs = {"past the size in memory": bytes(longer)}
        # The other layouts of the official builds, with and without relocations.
        contents = {b".text": text, b".rdata": texts, b".data": LOGS}
        for names in (b".text .rdata .data .ndata .rsrc .reloc", b".text .rdata .data .idata .ndata .rsrc",
                      b".text .data .rdata .bss .idata .ndata .rsrc", b".text .data .rdata .bss .idata .ndata .rsrc .reloc"):
            stubs[names] = program(*((name, contents.get(name, b"")) for name in names.split()))
        for name, stub in stubs.items():
            with self.subTest(name):
                self.assert_read(framed(body, size, stub))

    def test_a_mark_is_only_where_the_compiler_puts_it(self):
        body, size = self.logging_installer()
        text, texts = METHOD_MARKS["lzma"], marks(solid=True)
        # The texts and tables, which are only in the code.
        found = {
            "the text of every build": "verifying installer: %d%%".encode("utf-16-le"),
            "the one of an ANSI build": b"verifying installer: %d%%",
            "the text of a solid stream": "unpacking data: %d%%".encode("utf-16-le"),
            "the text of LogSet": LOGS,
            "the import of NSIS 3.06": b"SHGetKnownFolderPath",
            "a number of LZMA": struct.pack("<I", 1846),
            "the other one": struct.pack("<I", 3692),
            "the table of deflate": METHOD_MARKS["deflate"],
            "the number of bzip2": METHOD_MARKS["bzip2"],
        }
        # Short numbers, which some honest installers have by chance in their headers or resources.
        numbers = {
            "the flags of NSISBI": struct.pack("<I", 0xFFFFFF80),
            **{f"a character of the fork, {char:#x}": struct.pack("<I", char) for char in (0xE001, 0xE002, 0xE003)},
            "the size of a section": struct.pack("<BBI", 0x69, 0xC0, 4096),
        }
        # The sections of a program with relocations leave room after the table.
        sections = [(b".text", text), (b".rdata", texts), (b".data", LOGS), (b".ndata", b""), (b".rsrc", b""),
                    (b".reloc", b"")]
        own = program(*sections)
        self.assert_read(framed(body, size, own))
        for name, mark in {**found, **numbers}.items():
            in_headers = bytearray(own)
            in_headers[0x300:0x300 + len(mark)] = mark
            half = len(mark) // 2
            # The headers and the resources are of whoever builds the installer, so what they have tells nothing.
            ignored = {
                "in the resources": program(*sections[:4], (b".rsrc", mark), sections[5]),
                "in the headers": bytes(in_headers),
            }
            refused = {
                "in the relocations": program(*sections[:5], (b".reloc", mark)),
                "after the program": own + mark.ljust(512, b"\0"),
                "split between two sections": standard(text, texts.ljust(0x200 - half, b"\0") + mark[:half], mark[half:]),
            }
            for place, stub in ignored.items():
                with self.subTest(name, place=place):
                    self.assert_read(framed(body, size, stub))
            for place, stub in refused.items():
                with self.subTest(name, place=place):
                    self.assert_refused(framed(body, size, stub), self.STRAY)

    def test_the_version_and_the_texts_that_the_author_chooses_are_not_marks(self):
        body, size = self.logging_installer()
        text, texts = METHOD_MARKS["lzma"], marks(solid=True)

        def version(major, minor, build, revision):
            """The VS_FIXEDFILEINFO that VIProductVersion writes in the resources."""
            high, low = major << 16 | minor, build << 16 | revision
            return struct.pack("<13I", 0xFEEF04BD, 0x10000, high, low, high, low, 0x3F, 0, 4, 1, 0, 0, 0)

        # Each of these has the four bytes of a number that tells a method of compression.
        chosen = {"version " + ".".join(map(str, parts)): version(*parts)
                  for parts in ((1, 0, 0, 1846), (1, 0, 0, 3692), (1, 0, 13, 48032), (1, 0, 1846, 5))}
        for number, content in zip((1846, 3692, 900000, 1846), chosen.values()):
            self.assertIn(struct.pack("<I", number), content)
        # The texts as VIAddVersionKey writes them, and as a manifest has them.
        for mark in ("verifying installer: %d%%", "unpacking data: %d%%", "settings logging to %d", "SHGetKnownFolderPath"):
            chosen[mark] = mark.encode("utf-16-le")
            chosen[mark + " in ASCII"] = mark.encode("ascii")
        for name, content in chosen.items():
            with self.subTest(name):
                self.assert_read(framed(body, size, standard(text, texts, LOGS, content)))
                # Without the text of LogSet in its code, an installer has no LogText, whatever its resources have.
                self.assert_read(framed(body, size, standard(text, texts, b"", content)), "SectionSet")

    def test_a_program_of_another_layout_is_refused_when_it_has_a_text_of_nsis(self):
        body, size = self.logging_installer()
        text, texts = (b".text", METHOD_MARKS["lzma"]), (b".rdata", marks(solid=True))
        logs, rest = (b".data", LOGS), ((b".ndata", b""), (b".rsrc", b""))
        own = standard(text[1], texts[1], LOGS)
        self.assert_read(framed(body, size, own))

        def patched(at, value, stub=own):
            stub = bytearray(stub)
            struct.pack_into("<I", stub, at, value)
            return bytes(stub)

        # The entry of each section has its size in memory at 8, its address at 12, its size and offset in the file at 16
        # and 20 and its flags at 36.
        entry = [PE_AT + 24 + OPTIONAL + 40 * index for index in range(5)]
        resources = standard(text[1], texts[1], LOGS, b"icon")
        self.assert_read(framed(body, size, resources))
        at = struct.unpack_from("<I", resources, entry[4] + 20)[0]
        # A name fills 8 bytes with zeros after it.
        named = bytearray(own)
        named[entry[2]:entry[2] + 8] = b".data\0x\0"
        # The resources and what comes after them move up a page, so that only the file has more than the pages.
        crowded = program(text, (b".rdata", b"x", texts[1].ljust(0x1200, b"\0")), logs, *rest)
        odd = {
            "a name with more after its zero": bytes(named),
            "a text among the variables": program(text, texts, logs, (b".ndata", LOGS), rest[1]),
            "variables that are not zeros": program(text, texts, logs, (b".ndata", b"x"), rest[1]),
            "data of the code apart in the file": patched(entry[1] + 20, struct.unpack_from("<I", own, entry[2] + 20)[0]),
            "more in the file than its pages": crowded,
            "a section more than the longest layout has": program(*(
                (name, {b".text": text[1], b".rdata": texts[1], b".data": LOGS}.get(name, b""))
                for name in b".text .data .rdata .bss .idata .ndata .rsrc .reloc .xdata".split())),
            "another alignment in memory": patched(PE_AT + 56, 0x2000),
            "another alignment in the file": patched(PE_AT + 60, 0x1000),
            "a gap between sections": patched(entry[4] + 12, 0x6000),
            "sections at the same address": patched(entry[1] + 12, 0x1000),
            "no size in memory": patched(entry[4] + 8, 0),
            # The resources, whose data doesn't have to be right after the one before it.
            "part of a sector in the file": patched(entry[4] + 16, 4, resources),
            "data over the headers": patched(entry[4] + 20, 0, resources),
            "data that does not start at a sector": patched(entry[4] + 20, at - 16, resources),
            "another section that runs": patched(entry[2] + 36, 0x60000020),
            "code that does not run": patched(entry[0] + 36, 0x40000040),
            "another name": program((b".code", marks()), texts, logs, *rest),
            "a section missing": program(text, texts, logs),
            "a second section of a name": program(text, texts, (b".data", b""), logs, *rest),
            "a section in the place of the variables": program(text, texts, (b".data", b""), (b".xdata", LOGS), rest[1]),
            "another order": program(text, logs, texts, *rest),
            "a section after the relocations": program(text, texts, logs, *rest, (b".reloc", b""), (b".xdata", b"")),
            "not a program": own.replace(b"PE\0\0", b"NE\0\0"),
            "no headers": marks().ljust(512, b"\0"),
            "the text of an ANSI build": program((b".code", marks(encoding="ascii"))),
        }
        for name, stub in odd.items():
            with self.subTest(name):
                self.assert_refused(framed(body, size, stub), self.ODD)
        # Without a text of NSIS, such as when it is packed, the program is read with a warning as any other.
        status, out, err = self.run_tool(installer(header(ACTIONS), "lzma", patched(PE_AT + 56, 0x2000, program(
            (b".text", b"packed")))))
        self.assertEqual(status, 2)
        self.assertIn("Exec\t$TEMP\\keygen.exe", out)
        self.assertIn(self.UNKNOWN, err)

    def test_one_of_the_numbers_of_lzma_does_not_tell_it(self):
        # Official builds with another method can have one of the two.
        for number in (1846, 3692):
            stub = code("deflate", extra=struct.pack("<I", number))
            with self.subTest(number=number):
                self.assertEqual(self.run_tool(installer(header(ACTIONS), "deflate", stub))[::2], (0, ""))

    def test_the_code_of_the_installer_says_which_header_it_reads(self):
        # The first bytes of this solid deflate stream, 00 ff 30 00, are also the size of a stored header. That one starts
        # five bytes before the other, so its block table has other numbers of that one times 256, and its instruction and
        # its text are where the other has nothing.
        size = 0x30FF00
        text, offsets = table(["other.txt"])
        block = bytearray(header([(EXEC, "real.exe"), (RET,)]).ljust(size, b"\0"))
        struct.pack_into("<I", block, 32, 3)
        block[163:191] = struct.pack("<7i", DELETE, offsets["other.txt"], *[0] * 5)
        block[507:507 + len(text)] = text
        body = stored_deflate(struct.pack("<I", size) + block, 0x30FF)
        for solid, expected in ((True, "Exec\treal.exe"), (False, "DeleteFile\tother.txt")):
            with self.subTest(solid=solid):
                self.assertEqual(self.run_tool(framed(body, size, code("deflate", solid)))[1].splitlines()[0], expected)
        status, out, err = self.run_tool(framed(body, size, b"MZ" + bytes(510)))
        self.assertEqual((status, out), (2, ""))
        self.assertIn("more than one way", err)

    def test_what_can_change_without_the_code_is_not_looked_at(self):
        size = 1064
        block = bytearray(header(ACTIONS))
        for index, (offset, number) in enumerate(struct.iter_unpack("<II", bytes(block[4:4 + 8 * 5]))):
            if index > 1:
                struct.pack_into("<II", block, 4 + 8 * index, offset + size, number)
        struct.pack_into("<I", block, 4 + 8 + 4, 1)
        block[COMMON_HEADER:COMMON_HEADER] = bytes(size)
        own = marks(section=size)
        # The instruction of a longer section and the flags of NSISBI, as an honest installer can have them by chance.
        other = struct.pack("<BBII", 0x69, 0xC0, 4096, 0xFFFFFF80)
        stub = standard(own, rsrc=other)
        self.assertEqual(self.run_tool(installer(bytes(block), "lzma", stub))[::2], (0, ""))
        status, out, err = self.run_tool(installer(bytes(block), "lzma", program((b".text", own), magic=0x20B)))
        self.assertEqual((status, out), (2, ""))
        self.assertIn("of a 64-bit build", err)


class Output(ToolCase):
    def result(self, entries=ACTIONS):
        code, out, err = self.run_tool(installer(header(entries), "solid"))
        self.assertEqual(code, 0, err)
        return out

    def test_actions_are_printed_in_order(self):
        out = self.result()
        lines = out.split("\n")
        self.assertEqual(lines[:5], ["CreateDirectory\t$TEMP", "ExtractFile\tkeygen.exe", "Exec\t$TEMP\\keygen.exe",
                                     "DeleteFile\t$TEMP\\keygen.exe", "WriteRegStr\tHKCU\tSoftware\\Run\tStart\tevil.exe"])

    def test_every_instruction_is_counted(self):
        out = self.result()
        section = out[out.index("[Instructions]"):]
        self.assertIn("1\tExec", section)
        self.assertIn("1\tReturn", section)
        self.assertIn("1\tSleep", section)

    def test_jumps_to_an_address_in_a_variable_are_told(self):
        # Call to $0, then StrCmp that goes to $1 or $2, IntCmp with addresses alone or none, where it goes on, and Call 1.
        call, compare = (5, -1), (26, "a", "b", -2, -3)
        plain = [(28, 1, 1, 0, 2, 3), (5, 1), (RET,)]
        for entries, expected in (([call, *plain], "1 instruction jumps"), ([call, compare, *plain], "2 instructions jump"),
                                  (plain, None)):
            with self.subTest(expected=expected):
                last = self.result(entries).splitlines()[-1]
                note = "to an address kept in a variable, which this doesn't follow, so more may run than what is listed"
                self.assertEqual(last, f"[{expected} {note}]" if expected else "1\tReturn")

    def test_flow_control_isnt_printed_as_an_action(self):
        out = self.result()
        self.assertNotIn("Sleep", out[:out.index("[Instructions]")])

    def test_unknown_opcode_is_counted_by_number(self):
        self.assertIn("1\top99", self.result([(99, 0)]))

    def test_the_logging_distribution_numbers_its_instructions_apart(self):
        # LogText "a.txt", two of LockWindow and an opcode without a name.
        block = header([(63, 0, "a.txt"), (68, 0), (68, 1), (71,), (RET,)])
        # The official builds have their code in .text and texts in the other two.
        logs = standard(METHOD_MARKS["lzma"], marks(), LOGS)
        for stub, expected in ((logs, {"LogText": 1, "LockWindow": 2, "op70": 1, "Return": 1}),
                               (code(), {"SectionSet": 1, "FileWriteUTF16": 2, "op71": 1, "Return": 1})):
            with self.subTest(expected=expected):
                status, out, err = self.run_tool(installer(block, "stored", stub))
                self.assertEqual((status, err), (0, ""))
                counts = (line.split("\t") for line in out.split("[Instructions]\n")[1].splitlines())
                self.assertEqual({name: int(count) for count, name in counts}, expected)

    def test_the_command_that_an_uninstaller_starts_with_is_printed(self):
        copy, command = TEMP + "\\Un.exe", "notepad.exe"
        offsets = table([copy, command])[1]
        block = bytearray(header([(DELETE, copy), (DELETE, command), (RET,)]))
        struct.pack_into("<2i", block, 288, offsets[copy], offsets[command])
        data = bytearray(installer(bytes(block), "stored"))
        for flags, expected in ((2, "DeleteFile\t$TEMP\\Un.exe"), (3, "CopyAndRunItself\t$TEMP\\Un.exe\tnotepad.exe")):
            with self.subTest(flags=flags):
                data[data.index(MAGIC) - 4] = flags
                status, out, _ = self.run_tool(bytes(data))
                self.assertEqual((status, out.splitlines()[0]), (0, expected))
                self.assertIn("\n1\tReturn\n", out)

    def test_variables_are_spelled_out(self):
        cases = (("\x03耕", "$INSTDIR"), ("\x03肀", "$0"), ("\x03肁", "$1"), ("\x03肊", "$R0"), ("\x03肙", "$TEMP"))
        for stored, expected in cases:
            with self.subTest(expected=expected):
                self.assertIn(f"DeleteFile\t{expected}\\a.txt", self.result([(DELETE, stored + "\\a.txt")]))

    def test_numbers_past_127_use_the_second_run_of_bits(self):
        # 200 is 72 in the low 7 bits and 1 in the next 7, each with its high bit set.
        self.assertIn("DeleteFile\t$var200\\a.txt", self.result([(DELETE, "\x03臈\\a.txt")]))

    def test_shell_folders_and_language_strings_stay_visible(self):
        self.assertIn("$SHELL(0x2081)\\a.txt", self.result([(DELETE, "\x02₁\\a.txt")]))
        # Without a language table there is no text to show.
        code, out, err = self.run_tool(installer(header([(DELETE, "\x01肂")]), "solid"))
        self.assertEqual((code, "$LANG(2)" in out, "outside the blocks" in err), (2, True, True), out + err)

    def test_a_parameter_that_is_a_language_string_shows_its_text(self):
        # makensis stores $(name) as -index - 1, and each language table holds the text of index 0.
        cases = [([(1033, ["a.exe"]), (1046, ["a.exe"])], "a.exe", 0),
                 ([(1033, ["a.exe"]), (1046, ["b.exe"])], "[1033] a.exe | [1046] b.exe", 0),
                 # The installer would read outside the string table.
                 ([(1033, ["a.exe"]), (1046, [-5])], "[1033] a.exe | [1046] $LANG(0)", 2),
                 ([(1033, ["a.exe"]), (1046, [99999])], "[1033] a.exe | [1046] $LANG(0)", 2)]
        for tables, expected, status in cases:
            with self.subTest(expected=expected):
                block = language_header([(EXEC, -1), (EXEC, -1), (RET,)], tables)
                code, out, err = self.run_tool(installer(block, "solid"))
                self.assertEqual(code, status, err)
                self.assertEqual(out.split("\n")[:2], [f"Exec\t{expected}"] * 2)

    def test_language_strings_inside_others_are_resolved_in_each_language(self):
        # GetNSISString of the installer expands a language string inside a text in the language it
        # runs in, nested ones too. The CMD string holds FILE, which differs by language.
        tables = [(1033, ["notepad " + lang(1), "one.txt"]), (1046, ["notepad " + lang(1), "two.txt"])]
        expected = "[1033] notepad one.txt | [1046] notepad two.txt"
        block = language_header([(EXEC, -1), (EXEC, "start " + lang(0))], tables)
        code, out, err = self.run_tool(installer(block, "solid"))
        self.assertEqual(code, 0, err)
        self.assertEqual(out.split("\n")[:2], [f"Exec\t{expected}",
                                               "Exec\t[1033] start notepad one.txt | [1046] start notepad two.txt"])

    def test_language_strings_that_loop_or_grow_stop(self):
        # A string that holds itself keeps the placeholder, and one that doubles at each level is cut.
        tables = [(1033, ["x" + lang(0)] + [lang(k + 2) * 4 for k in range(15)] + ["abcdefgh"])]
        block = language_header([(EXEC, -1), (EXEC, -2), (RET,)], tables)
        code, out, err = self.run_tool(installer(block, "solid"))
        self.assertEqual(code, 2, err)
        self.assertIn("isn't shown whole", err)
        lines = out.split("\n")
        self.assertEqual(lines[0], "Exec\tx$LANG(0)")
        self.assertTrue(lines[1].endswith("[language strings cut at 8192 characters]"), lines[1][-60:])
        self.assertLess(len(lines[1]), 8300)
        # Strings that expand to nothing at every level are bounded by the count of expansions.
        tables = [(1033, [lang(k + 1) * 4 for k in range(15)] + [""])]
        code, out, err = self.run_tool(installer(language_header([(EXEC, -1), (RET,)], tables), "solid"))
        self.assertEqual(code, 2, err)
        self.assertEqual(out.split("\n")[0], "Exec\t[language strings cut at 8192 characters]")
        # The installer resolves any depth, so a text past the limit of this tool is told.
        for depth, status in ((16, 0), (17, 2)):
            tables = [(1033, [lang(k + 1) for k in range(depth - 1)] + ["real.exe"])]
            code, out, err = self.run_tool(installer(language_header([(EXEC, -1), (RET,)], tables), "solid"))
            self.assertEqual((code, "real.exe" in out), (status, status == 0), out + err)
        # The installer repeats one that holds itself, directly or through another, until its buffer is full.
        for texts, expected in ((["x" + lang(0)], "x$LANG(0)"), ([lang(1), "y" + lang(0)], "y$LANG(0)")):
            for tables, shown in (([(1033, texts)], expected),
                                  ([(1033, texts), (1046, ["a.exe"] * len(texts))], f"[1033] {expected} | [1046] a.exe")):
                code, out, err = self.run_tool(installer(language_header([(EXEC, -1), (RET,)], tables), "solid"))
                self.assertEqual((code, out.split("\n")[0]), (2, f"Exec\t{shown}"), err)
                self.assertIn("isn't shown whole", err)

    def test_long_text_outside_language_strings_is_never_cut(self):
        # 1800 variables spell out to 9000 characters, past the limit on what language strings add.
        text = TEMP * 1800 + "END_MARKER"
        code, out, err = self.run_tool(installer(header([(DELETE, text)]), "solid"), "--strings")
        self.assertEqual(code, 0, err)
        expected = "$TEMP" * 1800 + "END_MARKER"
        self.assertIn(f"DeleteFile\t{expected}\n", out)
        self.assertIn(f"\t{expected}\n", out[out.index("[Strings]"):])
        self.assertNotIn("cut at", out)

    def test_text_longer_than_the_installer_uses_is_marked(self):
        # GetNSISString stops at NSIS_MAX_STRLEN, nested language strings included. The file keeps
        # the whole text, which is printed, and a note says how much of it the installer can use.
        tables = [(1033, ["a" * 650, "b" * 650])]
        block = language_header([(EXEC, "example.exe " + lang(0) + lang(1) + "END_MARKER")], tables)
        code, out, err = self.run_tool(installer(block, "solid"))
        self.assertEqual(code, 0, err)
        lines = out.split("\n")
        self.assertEqual(lines[0], "Exec\texample.exe " + "a" * 650 + "b" * 650 + "END_MARKER")
        self.assertEqual(lines[1], "  (parameter 1 has at least 1322 characters, and the installer uses no more than its "
                                   "first 1024, or 8192 with the large-strings build of NSIS)")

    def test_output_stops_at_its_limit_and_says_so(self):
        # One long text used by many instructions would print its length times their number.
        entries = [(DELETE, "A" * 400000)] + [(DELETE, 1)] * 99
        data = bytearray(installer(header(entries), "solid"))
        data[data.index(MAGIC) - 4] |= 1  # What an uninstaller does before its instructions isn't one of them.
        code, out, err = self.run_tool(bytes(data))
        self.assertEqual(code, 2)
        self.assertIn("the output is incomplete", err)
        self.assertIn("[output stopped before instruction 83 of 100", out)
        self.assertEqual(sum(line.startswith("DeleteFile\t") for line in out.split("\n")), 83)
        self.assertIn("100\tDeleteFile", out[out.index("[Instructions]"):])
        # A text outside the table is told too.
        code, _, err = self.run_tool(installer(header([(EXEC, 1 << 20)] + entries), "solid"))
        self.assertEqual((code, ["outside the blocks" in err, "the output is incomplete" in err]), (2, [True, True]))

    def test_exec_shell_shows_its_options(self):
        # The SEE_MASK bits of 3.13, DDEWAIT and NO_UI by default, and the zero of compilers before.
        masks = [(0x700, "ExecShell /DOENVSUBST"), (0x500, "ExecShell"), (0x100, "ExecShell /ALLOWERRORUI"),
                 (0x50C, "ExecShell /INVOKEIDLIST"), (0, "ExecShell")]
        entries = [(EXEC_SHELL, "open", "x.exe", "", 1, mask) for mask, _ in masks]
        code, out, err = self.run_tool(installer(header(entries), "solid"))
        self.assertEqual(code, 0, err)
        self.assertEqual(out.split("\n")[:len(masks)], [f"{name}\topen\tx.exe" for _, name in masks])

    def test_strings_option_prints_the_table(self):
        code, out, err = self.run_tool(installer(header([(DELETE, "one"), (DELETE, "two")]), "solid"), "--strings")
        self.assertEqual(code, 0, err)
        section = out[out.index("[Strings]"):]
        self.assertIn("1\tone", section)
        self.assertIn("5\ttwo", section)

    def test_surrogate_pairs_make_one_character(self):
        self.assertIn("DeleteFile\t\U0001F600.txt", self.result([(DELETE, "\U0001F600.txt")]))

    def test_surrogates_without_their_pair_are_escaped(self):
        cases = {"a\ud83d": "a\\ud83d", "\ud83db": "\\ud83db", "\ude00x": "\\ude00x",
                 "\ude00\ud83d": "\\ude00\\ud83d", "\ud83d" + TEMP: "\\ud83d$TEMP",
                 "\ud83d\ud83d\ude00": "\\ud83d\U0001F600"}
        for stored, expected in cases.items():
            with self.subTest(expected=expected):
                self.assertIn(f"DeleteFile\t{expected}\n", self.result([(DELETE, stored)]))

    def test_root_keys_show_their_view(self):
        out = self.result([(WRITE_REG, signed(0x80000001 | 0x40000000), "K", "N", "D", 1, 1),
                           (WRITE_REG, 0, "K", "N", "D", 1, 1), (WRITE_REG, 0x1234, "K", "N", "D", 1, 1),
                           # DeleteRegKey keeps the view in its flags, next to the bit of a key.
                           (DELETE_REG, 0, signed(0x80000002), "K", 0, 1 | 0x200)])
        self.assertIn("WriteRegStr\tHKCU32\tK\tN\tD\nWriteRegStr\tSHCTX\tK\tN\tD\nWriteRegStr\troot 0x1234\tK\tN\tD\n"
                      "DeleteRegKey\tHKLM64\tK\n", out)

    def test_opcodes_that_no_compiler_writes_are_counted_by_number(self):
        out = self.result([(66,), (70,)])
        self.assertIn("1\top66", out)
        self.assertIn("1\top70", out)

    def test_control_characters_are_escaped(self):
        out = self.result([(DELETE, "red\x1b[31m.txt")])
        self.assertNotIn("\x1b", out)
        self.assertIn("\\u001b[31m", out)


class Plugins(ToolCase):
    def test_a_call_shows_what_was_pushed_for_it(self):
        push, call = (31,), (44, "nsExec.dll", "Exec")
        entries = [push + ("not for it",), (SLEEP, 5), push + ("",), push + ("cmd /c a.bat",), push + ("/TIMEOUT=9",), call,
                   call, push + ("x",), (31, 0, 1), call, (RET,)]
        code, out, err = self.run_tool(installer(header(entries), "solid"))
        self.assertEqual(code, 0, err)
        self.assertEqual(out.split("\n")[:3], ['CallInstDLL\tnsExec.dll\tExec\t/TIMEOUT=9\tcmd /c a.bat\t""'] +
                         ["CallInstDLL\tnsExec.dll\tExec"] * 2)

    def test_long_parameters_keep_their_place_among_the_others(self):
        first, second = "é" * 300, "b" * 256
        pushed = ["", first, "x", "", second, second, "y", first]
        entries = [(31, text) for text in pushed] + [(44, "a.dll", "f"), (31, second), (44, "a.dll", "g"), (RET,)]
        code, out, err = self.run_tool(installer(header(entries), "solid"))
        self.assertEqual(code, 0, err)
        self.assertEqual(out.split("\n")[:2], ["\t".join(["CallInstDLL", "a.dll", "f", *(text or '""' for text in reversed(pushed))]),
                                               f"CallInstDLL\ta.dll\tg\t{second}"])


class Limits(ToolCase):
    """The limits on work, output and cache hold for any input, with small limits set on a copy of
    the tool loaded as a module."""

    def setUp(self):
        super().setUp()
        loader = importlib.machinery.SourceFileLoader("nsis_script_limits", TOOL)
        self.tool = importlib.util.module_from_spec(importlib.util.spec_from_loader("nsis_script_limits", loader))
        loader.exec_module(self.tool)

    def main(self, data, *args):
        path = os.path.join(self.folder.name, "setup.exe")
        with open(path, "wb") as output:
            output.write(data)
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()), \
                unittest.mock.patch.object(sys, "argv", ["nsis-script", path, *args]):
            code = self.tool.main()
        return code, out.getvalue()

    def test_memory_does_not_grow_with_the_file(self):
        # Every way of reading the header has the rest of the file after it, which is 64 times what is let in memory.
        for layout in ("solid", "solid-deflate", "lzma", "deflate", "stored"):
            for stub in (None, bytes(512)):
                path = os.path.join(self.folder.name, "large.exe")
                with open(path, "wb") as output:
                    output.write(installer(header(ACTIONS), layout, stub))
                    output.truncate(256 << 20)
                with self.subTest(layout=layout, told=stub is None), contextlib.redirect_stdout(io.StringIO()), \
                        contextlib.redirect_stderr(io.StringIO()), \
                        unittest.mock.patch.object(sys, "argv", ["nsis-script", path]):
                    tracemalloc.start()
                    try:
                        self.assertEqual(self.tool.main(), 2 if stub else 0)
                        most = tracemalloc.get_traced_memory()[1]
                    finally:
                        tracemalloc.stop()
                    self.assertLess(most, 4 << 20)

    def test_memory_does_not_grow_with_the_uses_of_a_long_text(self):
        # Characters that take 4 bytes each, and 60 or so as an object of their own, that print as 6, and halves of pairs.
        for text in ("\U0001F600" * (1 << 16), "\U0001F600" + "\x05" * (1 << 16), "\ud800" * (1 << 16)):
            path = os.path.join(self.folder.name, "setup.exe")
            with open(path, "wb") as output:
                output.write(installer(header([(31, text)] + [(31, 1)] * 9 + [(44, 1, "f"), (RET,)]), "solid"))
            with self.subTest(text=text[:2]), open(os.devnull, "w", encoding="utf-8") as out, \
                    contextlib.redirect_stdout(out), unittest.mock.patch.object(sys, "argv", ["nsis-script", path]):
                tracemalloc.start()
                try:
                    self.assertEqual(self.tool.main(), 0)
                    most = tracemalloc.get_traced_memory()[1]
                finally:
                    tracemalloc.stop()
                self.assertLess(most, 4 << 20)

    def test_a_pipe_is_read_whole(self):
        # More than a pipe holds, with the first header past the first piece.
        data = installer(header(ACTIONS), "solid", code(solid=True).ljust((1 << 20) + 1024, b"\0"))
        expected = self.main(data)
        self.assertEqual(expected[0], 0)
        read_end, write_end = os.pipe()

        def write():
            with open(write_end, "wb") as output:
                output.write(data)

        writer = threading.Thread(target=write)
        writer.start()
        self.tool.open = lambda path, mode: open(read_end, mode)
        self.addCleanup(writer.join)
        self.assertEqual(self.main(data), expected)

    def test_output_never_passes_its_limit(self):
        self.tool.MAX_OUTPUT = 3000
        # A text that prints as it is and one that prints as escapes.
        for letter, length, uses in itertools.product("x\x05", (10, 200, 900, 2900, 5000), (1, 3, 40)):
            with self.subTest(letter=letter, length=length, uses=uses):
                entries = [(DELETE, letter * length)] + [(DELETE, 1)] * (uses - 1) + [(99 + k,) for k in range(uses)]
                code, out = self.main(installer(header(entries), "solid"), "--strings")
                self.assertLessEqual(len(out), self.tool.MAX_OUTPUT)
                if code:
                    self.assertRegex(out, "output stopped|strings stop")

    def test_decoding_stops_at_its_limit(self):
        # Without a cache every use decodes its text again, which the limit still bounds.
        self.tool.MAX_WORK, self.tool.MAX_CACHED = 5000, 0
        code, out = self.main(installer(header([(DELETE, "x" * 2000)] + [(DELETE, 1)] * 10), "solid"))
        self.assertEqual(code, 2)
        self.assertIn("since text processing reached its limit of 5000 work units", out)
        self.assertIn("11\tDeleteFile", out)

    def test_language_string_placeholders_count_as_work(self):
        # Without language tables every $(name) prints as a placeholder, which is decoding work too.
        self.tool.MAX_WORK, self.tool.MAX_CACHED = 5000, 0
        code, out = self.main(installer(header([(DELETE, lang(0) * 1000)] + [(DELETE, 1)] * 19), "solid"))
        self.assertEqual(code, 2)
        self.assertIn("since text processing reached its limit of 5000 work units", out)

    def test_cache_never_passes_its_limit(self):
        self.tool.MAX_CACHED = 50
        texts = [chr(ord("a") + k) * (5 + 7 * k) for k in range(8)]
        script = self.tool.Script(header([(DELETE, text) for text in texts]))
        for entry in script.entries():
            script.action(entry)
        self.assertLessEqual(script.cached, 50)
        self.assertLessEqual(sum(len(text) for text in script.resolved.values()), 50)

    def test_cache_limits_short_entries_independently_of_text_volume(self):
        self.tool.MAX_CACHE_ENTRIES = 2
        script = self.tool.Script(header([(DELETE, "a"), (DELETE, "b"), (DELETE, "c")]))
        self.assertEqual([script.action(entry)[1][0] for entry in script.entries() if entry[0] == DELETE],
                         ["a", "b", "c"])
        self.assertEqual(len(script.resolved), 2)
        self.assertEqual(script.cached, 2)

    def test_empty_and_invalid_offsets_cost_work_and_stay_out_of_the_cache(self):
        self.tool.MAX_WORK = 4
        script = self.tool.Script(header([(DELETE, "x")]))
        self.assertEqual(script.string(0), "")
        self.assertEqual(script.string(len(script.table)), "")
        self.assertEqual(script.resolved, {})
        with self.assertRaises(self.tool.OutOfWork):
            script.string(0)

    def test_cache_hits_cost_work(self):
        script = self.tool.Script(header([(DELETE, "x")]))
        self.assertEqual(script.string(1), "x")
        self.tool.MAX_WORK = script.work + 1
        self.assertEqual(script.string(1), "x")
        with self.assertRaises(self.tool.OutOfWork):
            script.string(1)

    def test_counts_cannot_print_without_the_instructions_heading(self):
        # The action and count fit individually, but the heading does not fit after the action.
        self.tool.MAX_OUTPUT = self.tool.STOP_ROOM + len("DeleteFile\tX\n\n1\tDeleteFile\n")
        code, out = self.main(installer(header([(DELETE, "X")]), "solid"), "--strings")
        self.assertEqual(code, 2)
        self.assertIn("[Instructions] isn't printed", out)
        self.assertNotIn("\n1\tDeleteFile\n", out)
        self.assertNotIn("\n[Strings]\n", out)

    def test_known_length_belongs_to_each_parameter(self):
        # Both print the same text, but only the first stores a 1025th character, the other a variable.
        prefix = "y" * 1020
        code, out = self.main(installer(header([(DELETE, prefix + "$TEMP"), (DELETE, prefix + TEMP)]), "solid"))
        self.assertEqual(code, 0)
        lines = out.split("\n")
        self.assertEqual(lines[0], lines[2])
        self.assertIn("has at least 1025 characters", lines[1])
        self.assertTrue(lines[3].startswith("DeleteFile\t") or lines[3] == "", lines[3][:40])

    def test_read_env_str_takes_the_signs_off_each_language(self):
        tables = [(1033, ["%TEMP%"]), (1046, ["%PATH%"])]
        code, out = self.main(installer(language_header([(27, 0, -1, 1)], tables), "solid"))
        self.assertEqual(code, 0)
        self.assertEqual(out.split("\n")[0], "ReadEnvStr\t[1033] TEMP | [1046] PATH")


class Failures(ToolCase):
    def test_version_says_which_one_runs(self):
        code, out, err = self.run_tool(b"", "--version")
        self.assertEqual((code, err), (0, ""))
        self.assertRegex(out.replace("\r\n", "\n"), r"\Ansis-script (\(Python\)|[0-9.]+ \(Rust\))\n\Z")

    def test_not_an_installer(self):
        code, out, err = self.run_tool(b"MZ" + bytes(4096))
        self.assertEqual(code, 2)
        self.assertIn("no NSIS header", err)

    def test_ansi_installer_is_refused(self):
        code, out, err = self.run_tool(installer(header(ACTIONS, ansi=True), "stored"))
        self.assertEqual(code, 2)
        self.assertIn("ANSI", err)

    def test_corrupt_stream_is_refused(self):
        data = bytearray(installer(header(ACTIONS), "solid"))
        data[-40:] = bytes(40)
        code, out, err = self.run_tool(bytes(data))
        self.assertEqual(code, 2)
        self.assertIn("nsis-script:", err)

    def test_bzip2_is_named_in_both_layouts(self):
        block = header(ACTIONS)
        for solid, body in ((False, struct.pack("<I", 0x80000000 | 200) + bytes(200)), (True, bytes(200))):
            with self.subTest(solid=solid):
                status, _, err = self.run_tool(framed(body, 4000, code("bzip2", solid)))
                self.assertEqual(status, 2)
                self.assertIn("compressed with bzip2", err)
        # The header can be stored in an installer of any method.
        self.assertEqual(self.run_tool(installer(block, "stored", code("bzip2")))[::2], (0, ""))

    def test_absurd_header_size_is_refused(self):
        data = bytearray(installer(header(ACTIONS), "stored"))
        position = data.index(MAGIC) + len(MAGIC)
        for size, said in ((0, "makes no sense"), ((1 << 26) + 1, "has 67108865 bytes, more than the 67108864 that this reads")):
            struct.pack_into("<I", data, position, size)
            code, out, err = self.run_tool(bytes(data))
            self.assertEqual((code, out), (2, ""))
            self.assertIn(said, err)

    def test_code_that_the_header_does_not_count_is_refused(self):
        cases = {"callback": (108, 7), "jump": (300 + 4, 9), "text": (300 + 28 * 2 + 4, 4000), "page": (4, 236)}
        entries = [(5, 1), (SLEEP, 5), (DELETE, "a.txt"), (RET,)]
        for name, (offset, value) in cases.items():
            with self.subTest(case=name):
                block = bytearray(header(entries))
                self.assertEqual(self.run_tool(installer(bytes(block), "stored"))[0], 0)
                struct.pack_into("<i", block, offset, value)
                code, _, err = self.run_tool(installer(bytes(block), "stored"))
                self.assertEqual(code, 2)
                self.assertIn("outside the blocks its header declares", err)

    def test_the_size_of_a_section_comes_from_the_code_of_the_installer(self):
        # Two sections of 1064 bytes in the header, where the installer reads one of 2128.
        size, count = 1064, 2
        block = bytearray(header(ACTIONS))
        for index, (offset, number) in enumerate(struct.iter_unpack("<II", bytes(block[4:4 + 8 * 5]))):
            if index > 1:
                struct.pack_into("<II", block, 4 + 8 * index, offset + size * count, number)
        struct.pack_into("<I", block, 4 + 8 + 4, count)
        block[COMMON_HEADER:COMMON_HEADER] = bytes(size * count)
        body = struct.pack("<I", len(block)) + block
        for multiplier, expected in ((size, 0), (2 * size, 2)):
            with self.subTest(multiplier=multiplier):
                status, _, err = self.run_tool(framed(body, len(block), code(section=multiplier)))
                self.assertEqual(status, expected, err)
                self.assertNotIn("is packed", err)
        # Without that number in the code the script still prints, and the status says that it wasn't checked.
        status, out, err = self.run_tool(framed(body, len(block), code()))
        self.assertEqual(status, 2)
        self.assertIn("[Instructions]", out)
        self.assertIn("the code of this installer is packed", err)

    def test_the_code_of_a_fork_with_other_formats_is_not_the_usual_one(self):
        # NSISBI looks for flags of the first header outside of its own 7.
        for mask, expected in ((0xFFFFFFF0, 0), (0xFFFFFF80, 2)):
            with self.subTest(mask=hex(mask)):
                status, _, err = self.run_tool(installer(header(ACTIONS), "stored", code(extra=struct.pack("<I", mask))))
                self.assertEqual(status, expected)
                self.assertEqual("isn't the usual one" in err, bool(expected))

    def test_code_that_goes_past_the_last_instruction_is_refused(self):
        # What follows the header in memory runs too, so it is refused with nothing of note in the header itself.
        hidden = struct.pack("<7i", EXEC, 1, 0, 0, 0, 0, 0)
        for last, expected in (((DELETE, "a.txt"), 2), ((RET,), 0)):
            for rest in (hidden, b""):
                with self.subTest(last=last[0], hidden=bool(rest)):
                    block = bytearray(header([(SLEEP, 5), last]))
                    struct.pack_into("<i", block, 108, 0)  # .onInit
                    block += bytes(-(len(block) - COMMON_HEADER) % 28) + rest
                    self.assertEqual(self.run_tool(installer(bytes(block), "stored"))[0], expected)

    def test_instructions_that_change_the_installer_are_refused(self):
        # SectionSet of the address of the code, and SetFlag and IfFlag past the flags.
        for entry in ((63, 1, 1, -4), (13, 14, 1), (14, 0, 0, 14)):
            with self.subTest(opcode=entry[0]):
                self.assertEqual(self.run_tool(installer(header([entry, (RET,)]), "stored"))[0], 2)
        allowed = [(63, 1, 1, -3), (13, 13, 1), (14, 0, 0, 13), (RET,)]
        self.assertEqual(self.run_tool(installer(header(allowed), "stored"))[0], 0)

    def test_colors_outside_of_their_block_are_refused(self):
        # The installer writes the brush that it makes into them. Here they are the last 48 bytes of the header.
        for place, expected in ((0, 0), (24, 0), (12, 2), (48, 2), (-24, 2)):
            block = bytearray(header([(36, 0, place), (RET,)]) + bytes(48))
            struct.pack_into("<I", block, 4 + 8 * 5, len(block) - 48)
            with self.subTest(place=place):
                self.assertEqual(self.run_tool(installer(bytes(block), "stored"))[0], expected)
        # A block of colors over the instructions
        struct.pack_into("<i", block, COMMON_HEADER + 8, 0)
        struct.pack_into("<I", block, 4 + 8 * 5, COMMON_HEADER)
        self.assertEqual(self.run_tool(installer(bytes(block), "stored"))[0], 2)

    def test_an_instruction_that_writes_outside_of_the_variables_is_refused(self):
        def is_refused(entry, logs=False, loads_image=True):
            script = load_tool().Script(header([entry]), logs, loads_image=loads_image)
            list(script.entries())
            return bool(script.hidden)

        last, writes = (1 << 14) - 1, {
            1: [(opcode,) for opcode in (15, 18, 19, 24, 25, 27, 29, 30, 35, 38, 42, 43, 49, 52, 53, 55, 60, 61)] + [(31, 0, 1)],
            2: [(opcode,) for opcode in (17, 42, 43, 57, 61, 63, 64, 65, 69)]}
        for field, entries in writes.items():
            for entry in entries:
                entry = [*entry, *[0] * (7 - len(entry))]
                for value, expected in ((0, False), (last, False), (last + 1, True), (-1, True)):
                    entry[field] = value
                    self.assertEqual(is_refused(entry), expected, entry)
        # FindWindow, SendMessage, LoadAndSetImage, ExecWait and FileSeek take a negative one for none.
        for field, entry in ((1, (32,)), (1, (33,)), (1, (37,)), (2, (41, 0, 0, 1)), (2, (58,))):
            entry = [*entry, *[0] * (7 - len(entry))]
            for value, expected in ((last, False), (last + 1, True), (-1, False)):
                entry[field] = value
                self.assertEqual(is_refused(entry), expected, entry)
        # Push, Exch and Exec have a text, a number or a place in the stack there, and so do the functions
        # that set a field of a section or the text of an installation type.
        others = [(31, last + 1), (31, last + 1, 0, 1), (41, 0, last + 1), (63, 0, last + 1, -2),
                  (64, 0, last + 1, 1)]
        for entry in others:
            self.assertFalse(is_refused(entry), entry)
        # SetBrandingImage has a text there, which was opcode 37 before NSIS 3.06.
        self.assertFalse(is_refused((37, last + 1), loads_image=False))
        for mark, expected in ((b"", 0), (b"SHGetKnownFolderPath", 2)):
            with self.subTest(mark=mark):
                block = header([(37, last + 1), (RET,)])
                self.assertEqual(self.run_tool(installer(block, "stored", code(extra=mark)))[0], expected)
        # LogText has a text in a logging build, where SectionSet is the next one.
        self.assertFalse(is_refused((63, 0, last + 1), True))
        self.assertTrue(is_refused((64, 0, last + 1, 2), True))
        self.assertTrue(is_refused((64, 1, 1, -4), True))

    def test_language_tables_that_do_not_fit_are_refused(self):
        block = bytearray(language_header([(EXEC, -1), (RET,)], [(1033, ["a.exe"])]))
        struct.pack_into("<I", block, 100, 9)
        self.assertEqual(self.run_tool(installer(bytes(block), "stored"))[0], 2)

    def test_a_language_string_after_the_last_one_is_a_doubt(self):
        # The table after the one of the first language starts with its number, which is also where the text "a" is.
        tables = [(1033, ["a"]), (1, ["a"])]
        for index, status, text in ((0, 0, "a"), (1, 2, "$LANG(1)")):
            code, out, err = self.run_tool(installer(language_header([(DELETE, -index - 1), (RET,)], tables), "stored"))
            self.assertEqual((code, out.split("\n")[0]), (status, "DeleteFile\t" + text))
            self.assertEqual("outside the blocks" in err, bool(status))

    def test_more_languages_than_there_are_numbers_for_are_a_doubt(self):
        block = bytearray(language_header([(DELETE, -1), (RET,)], [(1033, ["a"])]))
        count_at = 4 + 8 * 4 + 4
        block += block[-14:] * (1 << 16)
        for count, status, text, said in ((1 << 16, 0, "a", ""), ((1 << 16) + 1, 2, "$LANG(0)", "outside the blocks")):
            struct.pack_into("<I", block, count_at, count)
            code, out, err = self.run_tool(installer(bytes(block), "lzma"))
            self.assertEqual((code, out.split("\n")[0]), (status, "DeleteFile\t" + text))
            self.assertIn(said, err)

    def test_compressed_data_that_gives_too_little_is_refused(self):
        # Empty blocks of deflate before the header, up to what is read of the data for a header of this size.
        block = header(ACTIONS)
        last = stored_deflate(block, len(block))
        most = ((1 << 16) + 2 * len(block) - len(last)) // 5
        for empty, status in ((most, 0), (most + 1, 2)):
            packed = b"\0\0\0\xff\xff" * empty + last
            body = struct.pack("<I", 1 << 31 | len(packed)) + packed
            self.assertEqual(self.run_tool(framed(body, len(block), code("deflate")))[0], status)

    def test_a_text_that_goes_on_past_the_table_is_refused(self):
        block = header([(DELETE, "a.txt"), (RET,)])
        self.assertEqual(self.run_tool(installer(block, "stored"))[0], 0)
        cut = bytearray(block[:-2])
        struct.pack_into("<I", cut, 4 + 8 * 4, len(cut))
        self.assertEqual(self.run_tool(installer(bytes(cut), "stored"))[0], 2)

    def test_a_stream_that_only_the_installer_unpacks_is_refused(self):
        # The installer doesn't look at the check of the length of a stored block.
        block = header([(DELETE, "a.txt"), (RET,)])
        body = bytearray(stored_deflate(struct.pack("<I", len(block)) + block, 100))
        self.assertEqual(self.run_tool(framed(body, len(block), code("deflate", True)))[0], 0)
        body[3] ^= 1
        status, out, err = self.run_tool(framed(body, len(block), code("deflate", True)))
        self.assertEqual((status, out), (2, ""))
        self.assertIn("only the installer can unpack it", err)

    def test_a_solid_stream_where_the_installer_reads_its_own_output_is_refused(self):
        # It goes back a byte at the end of a block, and at the start of a piece of 16 KiB that byte is of its output.
        block = header([(DELETE, "x" * 80000), (RET,)])
        whole = struct.pack("<I", len(block)) + block
        for left, empty, expected in ((0, 0, 0), (1, 0, 2), (2, 0, 2), (3, 0, 0), (3, 1, 2), (4, 1, 2), (5, 1, 0)):
            cut = 3 * 16384 - left
            body = stored_deflate(whole, cut - 5)
            if empty:
                # A block of 10 bits that gives nothing goes before the next one.
                body = body[:cut] + struct.pack("<H", 2 | body[cut] << 10) + body[cut + 1:]
            with self.subTest(left=left, empty=empty):
                self.assertEqual(self.run_tool(framed(body, len(block), code("deflate", True)))[0], expected)
        # The end of a last block isn't one, and neither is the end of a block before the first full piece of output.
        for body in (deflate_data(whole), stored_deflate(whole, 16384 - 1 - 5)):
            self.assertEqual(self.run_tool(framed(body, len(block), code("deflate", True)))[0], 0)
        # An installer with a stream for each file writes all of the header at once.
        packed = stored_deflate(block, 3 * 16384 - 1 - 5)
        body = struct.pack("<I", 0x80000000 | len(packed)) + packed
        self.assertEqual(self.run_tool(framed(body, len(block), code("deflate")))[0], 0)
        # Neither is a place in the middle of a last block, where the bits can still go on to its end. Zero bytes are half of
        # this text and get the code 0, and the end of the block is rare and gets a code of ones only.
        text = ""
        for letter in "abcdefghijk":
            text = text * 3 + letter
        block = header([(DELETE, text[:44000]), (RET,)])
        compressor = zlib.compressobj(9, zlib.DEFLATED, -15, 9, zlib.Z_HUFFMAN_ONLY)
        body = compressor.compress(struct.pack("<I", len(block)) + block) + compressor.flush()
        self.assertGreater(len(body), 16384)
        self.assertEqual(self.run_tool(framed(body, len(block), code("deflate", True)))[0], 0)

    def test_a_header_of_another_size_is_refused(self):
        block = header([(DELETE, "a.txt"), (RET,)])
        for difference in (-1, 1):
            whole = struct.pack("<I", len(block) + difference) + block + bytes(8)
            for solid, body in ((False, whole), (True, lzma_data(whole))):
                with self.subTest(difference=difference, solid=solid):
                    status, out, err = self.run_tool(framed(body, len(block), code(solid=solid)))
                    self.assertEqual((status, out), (2, ""))
                    self.assertIn("isn't of the size", err)

    def test_data_past_its_declared_size_is_not_read(self):
        # The installer stops there, although the rest of the stream follows.
        block = header([(DELETE, "a.txt"), (RET,)])
        packed = lzma_data(block)
        for size, expected in ((len(packed), 0), (len(packed) // 2, 2)):
            with self.subTest(size=size):
                body = struct.pack("<I", 0x80000000 | size) + packed
                self.assertEqual(self.run_tool(framed(body, len(block), code()))[0], expected)

    def test_a_header_that_is_not_whole_is_refused(self):
        # The bytes that miss are past every block, so only the size tells.
        block = header([(DELETE, "a.txt"), (RET,)]) + bytes(8)
        for missing in (0, 1, 4):
            cut = block[:len(block) - missing]
            packed, whole = lzma_data(cut), lzma_data(block)
            bodies = {"solid": lzma_data(struct.pack("<I", len(block)) + cut), "stored": struct.pack("<I", len(block)) + cut,
                      "lzma": struct.pack("<I", 0x80000000 | len(packed)) + packed,
                      "lzma past the end of the file": struct.pack("<I", 0x80000000 | len(whole) + missing) + whole}
            for layout, body in bodies.items():
                with self.subTest(missing=missing, layout=layout):
                    status = self.run_tool(framed(body, len(block), code(solid=layout == "solid")))[0]
                    self.assertEqual(status, 2 if missing else 0)

    def test_a_distance_longer_than_the_dictionary_is_refused(self):
        # The installer wraps it, so it reads something else than liblzma does. The header itself can be longer than that.
        text = "".join(chr(0x4E00 + number * 7919 % 20000) for number in range(2048))
        block = header([(DELETE, text), (DELETE, text[:64]), (RET,)])
        # The second text repeats the first one 4098 bytes back, unless the compressor is limited to less.
        for limit, dictionary, expected in ((1 << 20, 1 << 20, 0), (1 << 20, 4096, 2), (1 << 20, 4098, 2), (4096, 4096, 0),
                                            (4096, 100, 2)):
            with self.subTest(limit=limit, dictionary=dictionary):
                body = bytearray(lzma_data(struct.pack("<I", len(block)) + block, limit))
                struct.pack_into("<I", body, 1, dictionary)
                status, out, _ = self.run_tool(framed(bytes(body), len(block), code(solid=True)))
                self.assertEqual((status, bool(out)), (expected, not expected))

    def test_a_table_of_literals_that_the_installer_makes_too_small_is_refused(self):
        block = header([(DELETE, "a.txt"), (RET,)])
        for lp, pb, expected in ((2, 1, 2), (1, 0, 2), (1, 1, 0), (0, 2, 0)):
            with self.subTest(lp=lp, pb=pb):
                filters = [{"id": lzma.FILTER_LZMA1, "lc": 1, "lp": lp, "pb": pb, "dict_size": 1 << 16}]
                packed = bytes([(pb * 5 + lp) * 9 + 1]) + struct.pack("<I", 1 << 16)
                packed += lzma.compress(block, format=lzma.FORMAT_RAW, filters=filters)
                status, out, _ = self.run_tool(framed(struct.pack("<I", 0x80000000 | len(packed)) + packed, len(block), code()))
                self.assertEqual((status, bool(out)), (expected, not expected))

    def test_a_header_at_the_start_of_the_file_is_not_the_installer(self):
        block = header([(DELETE, "a.txt"), (RET,)])
        code, _, err = self.run_tool(framed(struct.pack("<I", len(block)) + block, len(block), b""))
        self.assertEqual(code, 2)
        self.assertIn("no NSIS header", err)

    def test_an_ansi_installer_with_the_texts_of_a_unicode_one_is_refused(self):
        status, out, err = self.run_tool(installer(header([(DELETE, "a.txt"), (RET,)]), "stored", code(encoding="ascii")))
        self.assertEqual((status, out), (2, ""))
        self.assertIn("of an ANSI build", err)

    def test_the_unicode_fork_of_nsis_2_is_refused(self):
        numbers = [struct.pack("<I", number) for number in (0xE001, 0xE002, 0xE003)]
        # Its code tells it, or its texts when that is packed. In any other installer these are only characters.
        for name, stub, expected in (("fork", code(extra=b"".join(numbers)), True), ("packed", program((b".text", b"packed")), True),
                                     ("other", code(extra=numbers[0] + numbers[2]), False)):
            for text in ("\ue001\u8095\\a.txt", "\ue003\u8080"):
                with self.subTest(name, text=text):
                    status, out, err = self.run_tool(installer(header([(DELETE, text), (RET,)]), "stored", stub))
                    self.assertEqual((status, bool(out), "fork of NSIS 2" in err), (2 * expected, not expected, expected))

    def test_entries_past_the_end_are_refused(self):
        block = bytearray(header(ACTIONS))
        struct.pack_into("<I", block, 4 + 2 * 8 + 4, 1 << 24)
        code, out, err = self.run_tool(installer(bytes(block), "stored"))
        self.assertEqual(code, 2)
        self.assertIn("past the end", err)


if __name__ == "__main__":
    unittest.main()

FIXTURES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures", "nsis")


def official_fixtures():
    with open(os.path.join(FIXTURES, "manifest.json"), encoding="utf-8") as source:
        return json.load(source)["fixtures"]


def script_actions(release, latest):
    """What fixtures/nsis/fixture.nsi asks for, line by line, as nsis-script prints it. RegDLL and
    UnRegDLL show the function they call, Delete is DeleteFile and a language string shows the text
    of each language when they differ, English being 1033 and Brazilian Portuguese 1046."""
    lines = [
        "SetOutPath\t$INSTDIR", "ExtractFile\treadme.txt", "ExtractFile\tdata.bin",
        "SetFileAttributes\tC:\\X\\attributes.txt", "CreateDirectory\tC:\\X\\created",
        "Rename\tC:\\X\\old.txt\tC:\\X\\new.txt", "GetFullPathName\tC:\\X\\full.txt", "SearchPath\tsearched.exe",
        "DeleteFile\tC:\\X\\deleted.txt", "RMDir /r\tC:\\X\\removed", "ReadEnvStr\tREAD_VAR",
        "ExpandEnvStrings\t%EXPAND_VAR%\\x", "ExecShell\topen\tC:\\X\\shell.exe\t/shell",
        'Exec\t"C:\\X\\run.exe" /run', 'ExecWait\t"C:\\X\\wait.exe" /wait',
        "RegisterDLL\tC:\\X\\reg.dll\tDllRegisterServer", "RegisterDLL\tC:\\X\\unreg.dll\tDllUnregisterServer",
        "CallInstDLL\tC:\\X\\call.dll\tCallMe", "CreateShortcut\tC:\\X\\link.lnk\tC:\\X\\target.exe\t/params",
        "CopyFiles\tC:\\X\\from\\*.*\tC:\\X\\to", "WriteINIStr\tC:\\X\\file.ini\tSection\tKey\tValue",
        "DeleteINIStr\tC:\\X\\file.ini\tSection\tGone", "DeleteINISec\tC:\\X\\file.ini\tOld", "FlushINI\tC:\\X\\file.ini",
        "WriteRegStr\tHKCU\tSoftware\\NsisFixture\tStr\ttext",
        "WriteRegExpandStr\tHKLM\tSoftware\\NsisFixture\tExpand\t%TEMP%\\x",
        "WriteRegDWORD\tSHCTX\tSoftware\\NsisFixture\tDword\t0x1234",
        "WriteRegBin\tHKCR\tSoftware\\NsisFixture\tBin\t(REG_BINARY data)",
        "DeleteRegValue\tHKCU\tSoftware\\NsisFixture\tStr", "DeleteRegKey\tHKU\tSoftware\\NsisFixture",
        "FileOpen\tC:\\X\\opened.txt\tw", "FindFirst\tC:\\X\\*.log", "Abort\tstopped"]
    builtin = ["$0", "$9", "$R0", "$R9", "$CMDLINE", "$INSTDIR", "$OUTDIR", "$EXEDIR", "$LANGUAGE", "$TEMP", "$PLUGINSDIR",
               "$EXEPATH", "$EXEFILE", "$HWNDPARENT", "$_CLICK", "$_OUTDIR"]
    # Variables declared with Var follow the 32 that NSIS declares itself, in the order of the script.
    declared = [f"$var{32 + number - 1}" for number in (1, 96, 97)]
    # Shell folders keep the CSIDL for the current user in the low byte and the one for all users in
    # the high byte, as build.cpp of makensis pairs them. CSIDL_WINDOWS is 0x24, CSIDL_SYSTEM 0x25,
    # CSIDL_LOCAL_APPDATA 0x1C and CSIDL_COMMON_APPDATA 0x23. $LOCALAPPDATA is paired with itself in
    # 3.0 and with CSIDL_COMMON_APPDATA in 3.13.
    local_appdata = (0x1C, 0x1C) if release == "3.0" else (0x1C, 0x23)
    shell = [f"$SHELL({all_users << 8 | current:#x})" for current, all_users in ((0x24, 0x24), (0x25, 0x25), local_appdata)]
    lines += [f"DeleteFile\t{name}\\a" for name in builtin + declared + shell]
    lines.append("DeleteFile\tC:\\X\\$dollar")
    lines += ["DeleteFile\tC:\\X\\Ol\u00e1 \u00e7\u00e3o", "DeleteFile\tC:\\X\\\u65e5\u672c\u8a9e",
              "DeleteFile\tC:\\X\\\U0001F600", "DeleteFile\tC:\\X\\a\\u0001b\\u0004c\\u0009d"]
    if latest:
        lines += ["WriteRegMultiStr\tHKCU32\tSoftware\\NsisFixture\tMulti\t(REG_MULTI_SZ data)",
                  "WriteRegNone\tHKLM64\tSoftware\\NsisFixture\tNone\t(REG_NONE data)",
                  "DeleteRegKey\tHKLM64\tSoftware\\NsisFixture"]
    run = "[1046] C:\\X\\lang-pt.exe | [1033] C:\\X\\lang-en.exe"
    lines += [f"Exec\t{run}", f"WriteRegStr\tHKCU\tSoftware\\NsisFixture\\Lang\tLang\t{run}",
              'ExecShell\t""\tC:\\X\\verbless.exe', 'ExecShell\topen\tC:\\X\\hidden.exe\t""\tSW_HIDE',
              'WriteRegStr\tHKCU\tSoftware\\NsisFixture\t""\tdefault', 'DeleteRegValue\tHKCU\tSoftware\\NsisFixture\t""',
              # Up to NSIS 3.1, /ifempty only checks for subkeys, the one condition it had then.
              f"DeleteRegKey {'/ifnosubkeys' if release == '3.0' else '/ifempty'}\tHKCU\tSoftware\\NsisFixture\\Empty",
              "RMDir\tC:\\X\\empty",
              "RMDir /REBOOTOK\tC:\\X\\later", "DeleteFile /REBOOTOK\tC:\\X\\later.txt",
              "Rename /REBOOTOK\tC:\\X\\a.txt\tC:\\X\\b.txt", "GetFullPathName /SHORT\tC:\\X\\short.txt",
              "CopyFiles /SILENT /FILESONLY\tC:\\X\\from\\*.*\tC:\\X\\to", "FileOpen\tC:\\X\\read.txt\tr",
              "FileOpen\tC:\\X\\append.txt\ta"]
    return lines + ["WriteUninstaller\tC:\\X\\uninst.exe"]


def script_counts(latest):
    """How many times the script uses each instruction that nsis-script only counts."""
    counts = {"FileWrite": 1, "FileRead": 1, "FileSeek": 1, "FileClose": 1, "FindNext": 1, "FindClose": 1,
              "SectionSet": 1, "InstTypeSet": 1, "LockWindow": 1, "FileWriteUTF16": 1, "FileReadUTF16": 1}
    if latest:
        # GetKnownFolderPath and GetWinVer.
        counts["GetOSInfo"] = 2
    return counts


class OfficialBuilds(ToolCase):
    """Trimmed copies of installers that the official compilers built from fixtures/nsis/fixture.nsi."""

    def unpack(self, entry):
        with open(os.path.join(FIXTURES, entry["file"]), "rb") as source:
            data = lzma.decompress(source.read())
        self.assertEqual(hashlib.sha256(data).hexdigest(), entry["trimmed"]["sha256"])
        # The trimmed copy has zeros where the code of the installer was. A section takes 2072 bytes in these builds.
        method = {"lzma": "lzma", "bzip2": "bzip2"}.get(entry["defines"].get("COMPRESSOR"), "deflate")
        return code(method, "SOLID" in entry["defines"], section=2072) + data[512:]

    def readable(self):
        return {name: entry for name, entry in official_fixtures().items()
                if "ANSI" not in entry["defines"] and entry["defines"].get("COMPRESSOR") != "bzip2"}

    def test_every_action_of_the_script_is_printed(self):
        for name, entry in self.readable().items():
            with self.subTest(fixture=name):
                code, out, err = self.run_tool(self.unpack(entry))
                self.assertEqual(code, 0, err)
                printed = out[:out.index("\n\n[Instructions]")].split("\n")
                self.assertEqual(printed, script_actions(entry["release"], "LATEST" in entry["defines"]))

    def test_every_instruction_is_counted_under_its_name(self):
        for name, entry in self.readable().items():
            with self.subTest(fixture=name):
                code, out, err = self.run_tool(self.unpack(entry))
                self.assertEqual(code, 0, err)
                counts = {}
                for line in out[out.index("[Instructions]") + len("[Instructions]\n"):].strip().split("\n"):
                    number, instruction = line.split("\t")
                    counts[instruction] = int(number)
                actions = script_actions(entry["release"], "LATEST" in entry["defines"])
                expected = dict(script_counts("LATEST" in entry["defines"]))
                for line in actions:
                    # Options are printed after the name and counted under it.
                    instruction = line.split("\t")[0].split(" ")[0]
                    expected[instruction] = expected.get(instruction, 0) + 1
                for instruction, number in expected.items():
                    self.assertEqual(counts.get(instruction), number, instruction)
                # makensis never writes these, so their names must not show up.
                for absent in ("LogText", "GetLabelAddr", "GetFunctionAddr", "op66", "op70"):
                    self.assertNotIn(absent, counts)

    def test_a_header_off_the_512_byte_grid_is_not_the_installer(self):
        # The header of another installer hidden in the stub, as in the pixels of an icon. The
        # installer only looks for its first header at multiples of 512.
        fixtures = self.readable()
        decoy, real = self.unpack(fixtures["3.13-stored"]), self.unpack(fixtures["3.13-zlib"])
        stub = standard(marks("deflate", section=2072), rsrc=bytes(4) + decoy)
        code, out, err = self.run_tool(stub + real[real.index(MAGIC) - 4:])
        self.assertEqual(code, 0, err)
        self.assertEqual(out, self.run_tool(real)[1])
        code, _, err = self.run_tool(stub)
        self.assertEqual(code, 2)
        self.assertIn(f"the only NSIS header, at {stub.find(MAGIC) - 4:#x}, isn't at a multiple of 512", err)

    def test_flags_of_another_build_are_named(self):
        data = bytearray(installer(header([(DELETE, "a"), (RET,)]), "solid"))
        struct.pack_into("<I", data, data.find(MAGIC) - 4, 0x20)
        code, _, err = self.run_tool(bytes(data))
        self.assertEqual(code, 2)
        self.assertIn("has flags this doesn't know, 0x20", err)

    def test_unsupported_formats_are_refused_by_name(self):
        for name, entry in official_fixtures().items():
            if entry in self.readable().values():
                continue
            with self.subTest(fixture=name):
                code, _, err = self.run_tool(self.unpack(entry))
                self.assertEqual(code, 2)
                # bzip2 is found before the header is read, so an ANSI bzip2 installer would say bzip2.
                expected = "compressed with bzip2" if entry["defines"].get("COMPRESSOR") == "bzip2" else "ANSI installer"
                self.assertIn(expected, err)

    def test_fixtures_cover_every_variant(self):
        variants = {(entry["release"], entry["variant"]) for entry in official_fixtures().values()}
        expected = {("3.13", variant) for variant in ("zlib", "zlib-solid", "lzma", "lzma-solid", "stored", "bzip2",
                                                      "bzip2-solid", "ansi")}
        self.assertEqual(variants, expected | {("3.0", "lzma-solid")})

