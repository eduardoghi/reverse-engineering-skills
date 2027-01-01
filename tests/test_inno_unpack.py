"""Tests for bin/inno-unpack.

OfficialBuilds reads trimmed copies of installers that the official compiler of
each release built from fixtures/inno/fixture.iss. They keep neither the loader
nor the setup engine, so they don't run, but every command but engine reads them. What
the tool reports is compared with that script and with the files it installs, so
these tests check the record sizes and the decryption of the tool against the
compiler. fixtures/inno/README.md says how they were made.

The other tests build installers here, with the offset table, the compressed
blocks with a CRC every 4 KiB, the records of each format, the file chunks and the
encryption of Setup.FileExtractor.pas and Shared.EncryptionFunc.pas, as the
compiler writes them. The builder keeps its own copy of the record sizes, which
BuilderTables ties to the ones the official installers check. These installers
reach what the official ones don't, such as damaged files, external files, the
modified build and 6.4.0, which only appeared in a prerelease. The ciphers and
checksums are pinned to published vectors. The tests that need XXH128 are skipped
without the xxhash module. Run with `python3 -m unittest discover -s tests`.
"""
import argparse
import bz2
import contextlib
import errno
import hashlib
import importlib.machinery
import importlib.util
import io
import json
import lzma
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
import unittest
import zlib
from collections import namedtuple
from types import SimpleNamespace
from unittest.mock import Mock, patch

from tools import python_tool

try:
    import xxhash
except ImportError:
    xxhash = None

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
TOOL = python_tool("inno-unpack")
loader = importlib.machinery.SourceFileLoader("inno_unpack", TOOL)
spec = importlib.util.spec_from_loader("inno_unpack", loader)
inno = importlib.util.module_from_spec(spec)
loader.exec_module(inno)

LDR_ID = b"rDlPtS\xcd\xe6\xd7\x7b\x0b\x2a"
METHODS = {"stored": 0, "zip": 1, "bzip2": 2, "lzma": 3, "lzma2": 4}
MODIFIED_METHODS = {"lzma": 1, "lzma2": 2, "zip": 3, "bzip2": 4, "stored": 5}
LZMA_PROPS = bytes([0x5D]) + struct.pack("<I", 1 << 20)
LZMA_FILTER = {"id": lzma.FILTER_LZMA1, "lc": 3, "lp": 0, "pb": 2, "dict_size": 1 << 20}
KDF_ITERATIONS = 100
BASE_NONCE = bytes(range(100, 124))

# The builder's own copy of the record sizes of each format, in the order of the Layout of the
# tool. BuilderTables ties it to the official installers in fixtures/inno.
Layout = namedtuple("Layout", "header_strings header_fixed compress_offset language_strings language_fixed "
                              "component_fixed task_fixed file_strings file_ansi file_fixed icon_fixed "
                              "registry_fixed run_strings run_fixed location_fixed")
LAYOUTS = {
    "5.5.7": Layout(28, 157, 138, 6, 21, 42, 26, 10, 0, 43, 32, 29, 13, 27, 74),
    "6.0.0": Layout(30, 167, 148, 6, 21, 42, 26, 10, 0, 43, 32, 29, 13, 27, 74),
    "6.1.0": Layout(30, 167, 148, 6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 74),
    "6.3.0": Layout(32, 166, 148, 6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 75),
    "6.4.0": Layout(32, 177, 160, 6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 87),
    "6.4.0.1": Layout(32, 177, 160, 6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 87),
    "6.4.2": Layout(33, 177, 160, 6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 87),
    "6.4.3": Layout(33, 177, 160, 6, 21, 42, 26, 10, 0, 43, 48, 29, 13, 27, 85),
    "6.5.0": Layout(34, 133, 116, 6, 21, 42, 26, 15, 1, 77, 48, 29, 13, 27, 85),
    "6.5.2": Layout(34, 141, 124, 6, 21, 42, 26, 15, 1, 77, 48, 29, 13, 27, 89),
    "6.6.0": Layout(34, 149, 132, 4, 19, 42, 26, 15, 1, 77, 48, 29, 13, 27, 89),
    "6.6.1": Layout(34, 150, 133, 4, 19, 42, 26, 15, 1, 77, 48, 29, 13, 27, 89),
    "6.7.0": Layout(39, 162, 143, 4, 19, 39, 23, 15, 1, 80, 48, 29, 13, 27, 89),
    "7.0.0.1": Layout(39, 162, 143, 4, 19, 39, 23, 15, 1, 80, 48, 29, 14, 27, 89),
    "7.0.0.3": Layout(39, 166, 147, 4, 19, 39, 23, 15, 1, 81, 48, 30, 14, 28, 89),
    "7.1.1": Layout(38, 166, 147, 4, 19, 39, 23, 15, 1, 81, 48, 30, 14, 28, 89),
}
# The fork of 6.4.2 that uses XXH32, with a 64-byte salt and 16-byte digests.
MODIFIED_LAYOUTS = {"6.4.2": LAYOUTS["6.4.2"]._replace(header_fixed=225, compress_offset=208, location_fixed=71)}
# Where 6.4 keeps PasswordTest in the fixed part of the header.
HEADER_PASSWORD_TEST = 94

FIXTURES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures", "inno")


def apply_call_filter(data, step=0x10000):
    """TransformCallInstructions with Encode set, in blocks of 64 KiB like the compiler."""
    out = bytearray(data)
    for base in range(0, len(out), step):
        block = out[base:base + step]
        limit = len(block) - 4
        i = 0
        while i < limit:
            if block[i] in (0xE8, 0xE9):
                i += 1
                if block[i + 3] in (0x00, 0xFF):
                    address = (base + i + 4) & 0xFFFFFF
                    relative = block[i] | block[i + 1] << 8 | block[i + 2] << 16
                    if relative & 0x800000:
                        block[i + 3] ^= 0xFF
                    relative = (relative + address) & 0xFFFFFF
                    block[i:i + 3] = relative.to_bytes(3, "little")
                i += 4
            else:
                i += 1
        out[base:base + step] = block
    return bytes(out)


def code_like(size, seed=1):
    """Bytes full of CALL and JMP with operands near zero and past the sign bit."""
    out = bytearray()
    value = seed
    while len(out) < size:
        value = (value * 1103515245 + 12345) & 0x7FFFFFFF
        operand = value % 0x2000
        kind = value >> 13 & 3
        if kind == 0:
            out += b"\xE8" + struct.pack("<I", operand)
        elif kind == 1:
            out += b"\xE9" + struct.pack("<i", -operand - 1)
        elif kind == 2:
            out += b"\xE8" + struct.pack("<I", operand | 0x800000)
        else:
            out += b"\x90\x48\x89\xE5" + struct.pack("<I", value)
    return bytes(out[:size])


def compress(data, method):
    if method == "stored":
        return data
    if method == "zip":
        return zlib.compress(data)
    if method == "bzip2":
        return bz2.compress(data)
    if method == "lzma":
        return LZMA_PROPS + lzma.compress(data, format=lzma.FORMAT_RAW, filters=[LZMA_FILTER])
    return bytes([22]) + lzma.compress(data, format=lzma.FORMAT_RAW, filters=[
        {"id": lzma.FILTER_LZMA2, "dict_size": 2 << 22}])


def text(value):
    raw = value.encode("utf-16-le", "surrogatepass")
    return struct.pack("<I", len(raw)) + raw


def blob(value):
    return struct.pack("<I", len(value)) + value


def entry(strings, count, fixed, ansi=()):
    filled = list(strings) + [""] * (count - len(strings))
    return b"".join(text(value) for value in filled) + b"".join(blob(value) for value in ansi) + bytes(fixed)


def block(data, wide, compressed=True, checksum=zlib.crc32, encrypt=None):
    """A compressed block. Stored sizes are 32 bits before 6.7."""
    payload = LZMA_PROPS + lzma.compress(data, format=lzma.FORMAT_RAW, filters=[LZMA_FILTER]) if compressed else data
    if encrypt:
        payload = encrypt(payload)
    stored = bytearray()
    for pos in range(0, len(payload), 4096):
        piece = payload[pos:pos + 4096]
        stored += struct.pack("<I", checksum(piece)) + piece
    header = struct.pack("<Q" if wide else "<I", len(stored)) + bytes([1 if compressed else 0])
    return struct.pack("<I", checksum(header)) + header + bytes(stored)


def table(version, offset0, offset1, checksum=zlib.crc32, engine=(0, 0, 0), total=0):
    if version >= 2:
        body = LDR_ID + struct.pack("<I", 2) + struct.pack("<qqIIqqI", total, *engine, offset0, offset1, 0)
    else:
        body = LDR_ID + struct.pack("<IIIIIII", 1, total, *engine, offset0, offset1)
    return body + struct.pack("<I", checksum(body))


class Keys:
    """What the compiler derives from a password, written without the code of the tool."""

    def __init__(self, password, modified):
        self.salt = bytes(range(64 if modified else 16))
        encoded = password.encode("utf-16-le")
        if modified:
            self.key = hashlib.blake2b(encoded[:len(password)], digest_size=64, key=self.salt).digest()[16:48]
        else:
            self.key = hashlib.pbkdf2_hmac("sha256", encoded, self.salt, KDF_ITERATIONS, 32)
        self.test = self.cipher(0, -1)(bytes(4))

    def cipher(self, start_offset, first_slice):
        return inno.XChaCha20(self.key, inno.nonce_for(BASE_NONCE, start_offset, first_slice))


class FileSpec:
    def __init__(self, dest, data=b"", call_filter=False, language="", check="", regserver=False, source="",
                 external=False, uninstaller=False, location=None, after="", before="", versions=b"", dontcopy=False,
                 index=None, dontverify=False):
        self.after, self.before, self.versions, self.dontcopy, self.index = after, before, versions, dontcopy, index
        self.dest, self.data, self.call_filter = dest, data, call_filter
        self.language, self.check, self.regserver = language, check, regserver
        self.source, self.external, self.uninstaller = source, external, uninstaller
        self.location, self.dontverify = location, dontverify


def build(version="7.1.1", files=(), method="lzma", solid=True, run=(), uninstall_run=(), registry=(), ini=(),
          delete=(), icons=(), code=b"", encryption=0, encrypted_chunk=False, embedded=True, bad_digest=False,
          uncompressed_blocks=False, unstored_chunk=False, claimed_size=None, password=None, modified=False,
          engine=b"", code64=False, wizard_images=(), versions=b"", messages=0, dirs=(),
          libraries=(b"MZ decompressor", b"", b""), arc4=False, trailing=b""):
    layout = MODIFIED_LAYOUTS[version] if modified else LAYOUTS[version]
    numbers = tuple(int(part) for part in version.split("."))
    wide_blocks = numbers >= (6, 7)
    modern = numbers >= (6, 5)
    files = list(files)
    checksum = inno.xxh32 if modified else zlib.crc32
    keys = Keys(password, modified) if password is not None else None
    if keys:
        encrypted_chunk = True

    def seal(chunk, start):
        return keys.cipher(start, 0)(chunk) if keys else chunk

    stored = [item for item in files if not item.external and not item.uninstaller and item.location is None]
    indexes = {id(item): index for index, item in enumerate(stored)}
    for item in files:
        if item.location is not None:
            indexes[id(item)] = indexes[id(item.location)]

    area = bytearray()
    locations = bytearray()
    chunks = []
    if solid:
        solid_data = b"".join(apply_call_filter(item.data) if item.call_filter else item.data for item in stored)
        chunks.append((0, seal(compress(solid_data, "stored" if unstored_chunk else method), 0)))
    suboffset = 0
    start = 0
    for item in stored:
        filtered = apply_call_filter(item.data) if item.call_filter else item.data
        if not solid:
            start = len(area)
            area += b"zlb\x1a" + seal(compress(filtered, method), start)
            size = len(area) - start - 4
            suboffset = 0
        else:
            size = len(chunks[0][1])
        wide = layout.location_fixed == 89
        old_flags = layout.location_fixed in (71, 74, 75, 87)
        digest_name, digest_size = ("sha1", 20) if layout.location_fixed in (74, 75) else ("sha256", 32)
        digest = hashlib.new(digest_name, item.data).digest()
        if modified:
            digest_size = 16
            digest = xxhash.xxh128(item.data).digest()[::-1] if xxhash else bytes(16)
        if bad_digest:
            digest = bytes(digest_size)
        call_bit, encrypted_bit, compressed_bit = (4, 6, 7) if old_flags else (2, 3, 4)
        flags = 0
        if item.call_filter:
            flags |= 1 << call_bit
        if encrypted_chunk:
            flags |= 1 << encrypted_bit
        if method != "stored" and not unstored_chunk:
            flags |= 1 << compressed_bit
        record = struct.pack("<ii", 0, 0) + struct.pack("<Q" if wide else "<I", start)
        length = len(item.data) if claimed_size is None else claimed_size
        record += struct.pack("<qqq", suboffset, length, size) + digest + bytes(16)
        record += flags.to_bytes(2 if old_flags else 1, "little")
        record += bytes(layout.location_fixed - len(record))
        locations += record
        suboffset += len(filtered)
    if solid:
        area += b"zlb\x1a" + chunks[0][1]

    has_issig = layout.file_ansi > 0
    counts = [1, messages, 0, 0, 0, 0, len(dirs)] + ([0] if has_issig else [])
    counts += [len(files), len(stored), len(icons), len(ini), len(registry), len(delete), 0, len(run), len(uninstall_run)]
    header_fixed = bytearray(layout.header_fixed)
    struct.pack_into(f"<{len(counts)}i", header_fixed, 0, *counts)
    if code64:
        # Inno Setup 7.1.1 stores CompiledCodeVersion after the 17 entry counts.
        struct.pack_into("<I", header_fixed, 68, 0x87010100)
    # The limits of the whole installer follow the entry counts and, in the formats that have it, CompiledCodeVersion.
    at = 4 * len(counts) + (4 if version in ("7.0.0.3", "7.1.1") and not modified else 0)
    header_fixed[at:at + len(versions)] = versions
    header_fixed[layout.compress_offset] = (MODIFIED_METHODS if modified else METHODS)[method]
    if keys and not modern:
        fields = keys.test + keys.salt + struct.pack("<i", KDF_ITERATIONS) + BASE_NONCE
        header_fixed[HEADER_PASSWORD_TEST:HEADER_PASSWORD_TEST + len(fields)] = fields

    decompressor, arc4_library, seven_zip = libraries
    if arc4:
        # shEncryptionUsed is the 38th option in 5.5 and the 37th from 6.0 to 6.3, in the set that ends the header.
        position = layout.compress_offset + (11 if version == "6.3.0" else 13) + 4
        header_fixed[position] |= 1 << (5 if version == "5.5.7" else 4)
    header_strings = ["Demo App", "Demo App 1.0", "demo-id", "", "Example Publisher", "", "", "", "", "1.0"]
    if seven_zip:
        # SevenZipLibraryName. 7.1.1 dropped the BaseFilename that came before it.
        header_strings += [""] * ((32 if version == "7.1.1" else 33) - len(header_strings)) + ["is7zxa.dll"]
    setup0 = entry(header_strings, layout.header_strings, header_fixed, ansi=(b"", b"", b"", code))
    setup0 += entry(["english"], layout.language_strings, bytes(layout.language_fixed), ansi=(b"", b"", b"", b""))
    setup0 += b"".join(entry(["name", "text"], 2, bytes(4)) for _ in range(messages))
    for strings in dirs:
        setup0 += entry(strings, 7, bytes(27))
    for item in files:
        fixed = bytearray(layout.file_fixed)
        offset = 33 * layout.file_ansi
        location = -1 if item.external or item.uninstaller else indexes[id(item)]
        struct.pack_into("<i", fixed, offset + 20, location if item.index is None else item.index)
        fixed[offset:offset + len(item.versions)] = item.versions
        if item.dontcopy:
            fixed[offset + 40 + (1 if layout.file_fixed == 81 else 0)] = 1 << 3
        if item.regserver:
            fixed[offset + 38 + (1 if layout.file_fixed == 81 else 0)] = 1 << 4
        if item.dontverify:
            fixed[offset + 40 + (1 if layout.file_fixed == 81 else 0)] |= 1 << 7
        if item.uninstaller:
            fixed[-1] = 1
        strings = [item.source, item.dest, "", "", "", "", item.language, item.check, item.after, item.before]
        setup0 += entry(strings, layout.file_strings, fixed, ansi=(b"",) * layout.file_ansi)
    for strings in icons:
        setup0 += entry(strings, 13, bytes(layout.icon_fixed))
    for strings in ini:
        setup0 += entry(strings, 10, bytes(21))
    for root, kind, strings, *options in registry:
        fixed = bytearray(layout.registry_fixed)
        struct.pack_into("<I", fixed, 20, root)
        fixed[26] = kind
        if options:
            fixed[-2] = options[0]
        setup0 += entry(strings, 9, fixed)
    for kind, *strings in delete:
        fixed = bytearray(21)
        fixed[20] = kind
        setup0 += entry(strings, 7, fixed)
    for entries in (run, uninstall_run):
        for strings, wait, options in entries:
            fixed = bytearray(layout.run_fixed)
            fixed[24] = wait
            fixed[26 if layout.run_fixed == 28 else 25] = options
            setup0 += entry(strings, layout.run_strings, fixed)
    if version == "5.5.7":
        # 5.5 stores exactly one wizard image and one small image, with no count before them.
        setup0 += b"".join(blob(image) for image in (list(wizard_images) + [b"", b""])[:2])
    else:
        setup0 += struct.pack("<i", len(wizard_images))
        setup0 += b"".join(blob(image) for image in wizard_images)
        # The small images, then the background images from 6.7 on and the dark style of all from 6.6 on.
        setup0 += struct.pack("<ii", 1, 3) + b"BM\0"
        if numbers >= (6, 7):
            setup0 += struct.pack("<iiii", 0, -1, -1, -1)
        elif numbers >= (6, 6):
            setup0 += struct.pack("<ii", -1, -1)
    if method in ("zip", "bzip2"):
        setup0 += blob(decompressor)
    if arc4:
        setup0 += blob(arc4_library)
    if seven_zip:
        setup0 += blob(seven_zip)
    setup0 += trailing

    data = b"Inno Setup Setup Data (" + version.encode() + b")" + (b" (u)" if version == "5.5.7" else b"")
    data += bytes(64 - len(data))
    if modern:
        fields = bytes(48)
        if keys:
            fields = keys.salt + struct.pack("<i", KDF_ITERATIONS) + BASE_NONCE + keys.test
            encryption = encryption or 1
        body = bytes([encryption]) + fields
        data += struct.pack("<I", zlib.crc32(body)) + body
    full = keys is not None and encryption == 2
    compressed = not uncompressed_blocks
    data += block(setup0, wide_blocks, compressed, checksum, keys.cipher(0, -2) if full else None)
    data += block(bytes(locations), wide_blocks, compressed, checksum, keys.cipher(0, -3) if full else None)

    # The ID also sits in the loader code, without a table behind it.
    stub = b"MZ" + bytes(62) + LDR_ID + struct.pack("<I", 1) + bytes(40)
    size = 2 if modern else 1
    offset0 = len(stub) + (64 if modern else 44)
    offset1 = offset0 + len(data)
    # The engine is filtered as one piece and stored as a block, after everything else.
    filtered_engine = apply_call_filter(engine, max(len(engine), 1))
    stored_engine = block(filtered_engine, wide_blocks, checksum=checksum) if engine else b""
    location = (offset1 + len(area), len(engine), checksum(engine) & 0xFFFFFFFF)
    total = offset1 + len(area) + len(stored_engine)
    offsets = table(size, offset0, offset1 if embedded else 0, checksum, location, total)
    return stub + offsets + data + bytes(area) + stored_engine


def ifps(types, externals, code, global_types=(), additional=(), shared=False):
    """A compiled script with an exported MAIN and optional additional procedures. shared points them all to the body
    of MAIN."""
    bodies = [(b"MAIN", code), *additional]

    def procs(offset):
        out = bytearray()
        for name, declaration in externals:
            raw = name.encode()
            out += bytes([3, len(raw)]) + raw + struct.pack("<I", len(declaration)) + declaration
        for name, body in bodies:
            out += bytes([2]) + struct.pack("<II", offset, len(code if shared else body))
            out += blob(name) + blob(b"\0")
            offset += 0 if shared else len(body)
        return bytes(out)

    def assemble(offset):
        head = b"IFPS" + struct.pack("<IIIIII", 23, len(types), len(externals) + len(bodies), len(global_types), 0, 0)
        variables = b"".join(struct.pack("<IB", kind, 0) for kind in global_types)
        return head + b"".join(types) + procs(offset) + variables

    return assemble(len(assemble(0))) + (code if shared else b"".join(body for _, body in bodies))


def script_type(kind, name=None):
    """One type entry, with no attributes."""
    if name is None:
        return bytes([kind]) + struct.pack("<I", 0)
    return bytes([kind | 0x80]) + struct.pack("<I", len(name)) + name.encode() + struct.pack("<I", 0)


def constant(type_index, raw):
    return bytes([1]) + struct.pack("<I", type_index) + raw


def wide_constant(type_index, value):
    return constant(type_index, struct.pack("<I", len(value)) + value.encode("utf-16-le"))


class ToolCase(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)

    def write(self, data, name="setup.exe"):
        path = os.path.join(self.folder.name, name)
        with open(path, "wb") as output:
            output.write(data)
        return path

    def run_tool(self, *args):
        env = dict(os.environ, PYTHONIOENCODING="utf-8")
        result = subprocess.run([sys.executable, TOOL, *args], capture_output=True, env=env, timeout=120)
        # Text output ends its lines with CRLF on Windows.
        out, err = (stream.decode("utf-8").replace("\r\n", "\n") for stream in (result.stdout, result.stderr))
        return result.returncode, out, err

    def extract(self, data, *args):
        path = self.write(data)
        out = os.path.join(self.folder.name, "out")
        return (out, *self.run_tool("extract", path, out, *args))

    def read(self, *parts):
        with open(os.path.join(self.folder.name, "out", *parts), "rb") as source:
            return source.read()


class EveryFormat(ToolCase):
    def test_each_format_lists_and_extracts(self):
        program = code_like(200000)
        for version in LAYOUTS:
            with self.subTest(version=version):
                files = [FileSpec("{app}\\app.exe", program, call_filter=True), FileSpec("{app}\\readme.txt", b"hello"),
                         FileSpec("{tmp}\\sub\\data.bin", bytes(range(256)) * 300), FileSpec("", uninstaller=True),
                         FileSpec("{app}\\more.bin", source="https://example.com/more.bin", external=True)]
                data = build(version, files, run=[(["{app}\\app.exe", "/silent"], 0, 0)],
                             registry=[(0x80000002, 1, ["Software\\Demo", "Path", "{app}"])])
                path = self.write(data, f"setup-{version}.exe")
                code, out, err = self.run_tool("info", path)
                self.assertEqual(code, 0, err)
                self.assertIn(f"format\t{version}", out)
                self.assertIn("app\tDemo App", out)
                self.assertIn("publisher\tExample Publisher", out)
                self.assertIn("run\t1 on install", out)

                code, out, err = self.run_tool("list", path)
                self.assertEqual(code, 0, err)
                old = LAYOUTS[version].location_fixed in (74, 75)
                digest = hashlib.sha1(program) if old else hashlib.sha256(program)
                self.assertIn(f"{len(program)}\t{digest.name}:{digest.hexdigest()}\t{{app}}\\app.exe", out)
                self.assertIn("-\tuninstaller", out)
                self.assertIn("-\texternal\t{app}\\more.bin\tsource=https://example.com/more.bin", out)

                out_dir = os.path.join(self.folder.name, f"out-{version}")
                code, out, err = self.run_tool("extract", path, out_dir)
                self.assertEqual(code, 0, err + out)
                self.assertIn("3 files written", out)
                with open(os.path.join(out_dir, "app", "app.exe"), "rb") as source:
                    self.assertEqual(source.read(), program)
                with open(os.path.join(out_dir, "tmp", "sub", "data.bin"), "rb") as source:
                    self.assertEqual(source.read(), bytes(range(256)) * 300)
                code, out, err = self.run_tool("actions", path)
                self.assertEqual(code, 0, err)
                self.assertIn("name={app}\\app.exe\tparams=/silent", out)
                self.assertIn("root=HKLM\tsubkey=Software\\Demo\tname=Path\ttype=string\tdata={app}", out)

    def test_blocks_can_be_stored_uncompressed(self):
        path = self.write(build("6.0.0", [FileSpec("{app}\\a.txt", b"abc")], uncompressed_blocks=True))
        code, out, err = self.run_tool("list", path)
        self.assertEqual(code, 0, err)
        self.assertIn("{app}\\a.txt", out)


def official_fixtures():
    with open(os.path.join(FIXTURES, "manifest.json"), encoding="utf-8") as source:
        return json.load(source)["fixtures"]


def setup_format(entry):
    return re.search(r"\(([0-9.]+)\)", entry["setup_id"]).group(1)


# What fixtures/inno/fixture.iss asks for, as inno-unpack reports it. Each [Files] line gives the
# file in src, where it goes and what list adds after the name. tool.exe looks like an x86 program
# to the compiler, which applies its call filter to it in compressed chunks.
OFFICIAL_FILES = [("readme.txt", "{app}\\readme.txt", ""), ("data.bin", "{app}\\data\\data.bin", "\tcheck=WantData"),
                  ("tool.exe", "{app}\\tool.exe", ""), ("readme.txt", "{app}\\docs\\copy.txt", "")]
# actions leaves out skipifsilent and uninsdeletekey, which don't change what runs or what is
# deleted. The compiler stores a dword as hexadecimal text after a dollar sign.
OFFICIAL_ACTIONS = """\
[Run]
name={app}\\tool.exe\tparams=/first\tflags=postinstall nowait

[UninstallRun]
name={app}\\tool.exe\tparams=/remove

[Registry]
root=HKCU\tsubkey=Software\\DemoFixture\tname=Path\ttype=string\tdata={app}
root=HKCU\tsubkey=Software\\DemoFixture\tname=Runs\ttype=dword\tdata=$1

[Ini]
file={app}\\demo.ini\tsection=Main\tkey=Path\tvalue={app}

[InstallDelete]
name={app}\\old.txt\ttype=files

[Icons]
name={group}\\Demo Tool\ttarget={app}\\tool.exe"""
OFFICIAL_INFO = ["app\tDemo Fixture", "version\t1.0", "publisher\tExample Publisher", "app id\tDemoFixture",
                 "languages\tenglish", "run\t1 on install, 1 on uninstall", "registry\t2"]
# The [Setup] values of the script, by the names info gives them.
OFFICIAL_COMPRESSION = {"lzma2": "lzma2", "lzma": "lzma", "zip": "zip", "bzip": "bzip2", "none": "stored"}
OFFICIAL_ENCRYPTION = {"no": "none", "yes": "files", "full": "full"}


class OfficialBuilds(ToolCase):
    """Trimmed copies of installers that the official compiler of each release built from
    fixtures/inno/fixture.iss. What the tool reports is compared with that script and with the
    files in fixtures/inno/src."""

    def unpack(self, name, entry):
        """The path of the installer, checked against its hash, and the arguments of its password."""
        with open(os.path.join(FIXTURES, entry["file"]), "rb") as source:
            data = lzma.decompress(source.read())
        self.assertEqual(hashlib.sha256(data).hexdigest(), entry["trimmed"]["sha256"])
        return self.write(data, name + ".bin"), ("--password", entry["password"]) if entry["password"] else ()

    def sources(self):
        out = {}
        for source, _, _ in OFFICIAL_FILES:
            with open(os.path.join(FIXTURES, "src", source), "rb") as data:
                out[source] = data.read()
        return out

    def test_info(self):
        sources = self.sources()
        files = f"files\t{len(OFFICIAL_FILES) + 1} entries, {len(sources)} stored, {sum(map(len, sources.values()))} bytes"
        for name, entry in official_fixtures().items():
            with self.subTest(fixture=name):
                path, password = self.unpack(name, entry)
                code, out, err = self.run_tool("info", *password, path)
                self.assertEqual(code, 0, err)
                expected = [f"format\t{setup_format(entry)}", f"compression\t{OFFICIAL_COMPRESSION[entry['compression']]}",
                            f"encryption\t{OFFICIAL_ENCRYPTION[entry['encryption']]}", files, *OFFICIAL_INFO]
                for line in expected:
                    self.assertIn(line, out.splitlines())

    def test_list(self):
        sources = self.sources()
        for name, entry in official_fixtures().items():
            with self.subTest(fixture=name):
                path, password = self.unpack(name, entry)
                # The compiler keeps SHA-1 digests of the files before 6.4 and SHA-256 from 6.4.
                digest = "sha1" if tuple(map(int, setup_format(entry).split("."))) < (6, 4) else "sha256"
                expected = ["-\tuninstaller"] + [
                    f"{len(sources[source])}\t{digest}:{hashlib.new(digest, sources[source]).hexdigest()}\t{dest}{extra}"
                    for source, dest, extra in OFFICIAL_FILES]
                code, out, err = self.run_tool("list", *password, path)
                self.assertEqual(code, 0, err)
                self.assertEqual(out.splitlines(), expected)

    def test_actions(self):
        for name, entry in official_fixtures().items():
            with self.subTest(fixture=name):
                path, password = self.unpack(name, entry)
                code, out, err = self.run_tool("actions", *password, path)
                self.assertEqual(code, 0, err)
                self.assertEqual(out.strip(), OFFICIAL_ACTIONS)

    def test_extract(self):
        sources = self.sources()
        expected = {os.path.join("app", *dest[len("{app}\\"):].split("\\")): sources[source]
                    for source, dest, _ in OFFICIAL_FILES}
        for name, entry in official_fixtures().items():
            with self.subTest(fixture=name):
                path, password = self.unpack(name, entry)
                out_dir = os.path.join(self.folder.name, "out-" + name)
                code, out, err = self.run_tool("extract", *password, path, out_dir)
                self.assertEqual(code, 0, err + out)
                self.assertIn(f"{len(expected)} files written", out)
                written = {}
                for folder, _, names in os.walk(out_dir):
                    for file_name in names:
                        with open(os.path.join(folder, file_name), "rb") as source:
                            written[os.path.relpath(os.path.join(folder, file_name), out_dir)] = source.read()
                self.assertEqual(written, expected)

    def test_script(self):
        for name, entry in official_fixtures().items():
            with self.subTest(fixture=name):
                path, password = self.unpack(name, entry)
                code, out, err = self.run_tool("code", *password, path)
                self.assertEqual(code, 0, err)
                self.assertIn("\nMSGBOX\n", out)
                self.assertIn("\nWANTDATA\n", out)
                self.assertIn("\nInstall the data file?\n", out[out.index("[Strings]"):])
                code, out, err = self.run_tool("disasm", *password, path)
                self.assertEqual(code, 0, err)
                self.assertRegex(out, r"\[Procedure \d+\]\tWANTDATA\n")
                body = out.split("\tWANTDATA\n", 1)[1].split("\n\n", 1)[0]
                # MsgBox('Install the data file?', mbConfirmation, MB_YESNO) = IDYES, where mbConfirmation
                # is 1 in TMsgBoxType and MB_YESNO 4 and IDYES 6 come from the Windows headers.
                for part in (':= #"Install the data file?"', ":= #1", ":= #4", "call MSGBOX", "= #6"):
                    self.assertIn(part, body)
                # The compiler writes the DLL name in UTF-8, a break inside a case as a jump that drops
                # the selector, Cm_P2G, and from 6.0 on the event attribute that makes Setup run
                # ProbeWizard at InitializeWizard.
                self.assertRegex(out, r"\n\d+\tdll:files:bibliot\u00e9ca\.dll WinExec\n")
                # A class import is the class and the property up to the second |, then binary flags.
                self.assertRegex(out, r"\n\d+\tclass:TFORM\|CAPTION@\|\n")
                probe = out.split("\tPROBEWIZARD", 1)[1].split("\n\n", 1)[0]
                self.assertIn("pop2 goto", probe)
                self.assertIn("call dll:files:bibliot\u00e9ca.dll WinExec", probe)
                self.assertNotIn("can't decode", probe)
                if entry["release"].startswith("5."):
                    continue
                self.assertTrue(probe.startswith("\tevent InitializeWizard\n"), probe[:80])
                code, out, err = self.run_tool("disasm", *password, path, "--proc", "InitializeWizard")
                self.assertEqual(code, 0, err)
                self.assertIn("\tPROBEWIZARD\tevent InitializeWizard\n", out)

    def test_password(self):
        for name, entry in official_fixtures().items():
            if not entry["password"]:
                continue
            with self.subTest(fixture=name):
                path, _ = self.unpack(name, entry)
                code, _, err = self.run_tool("info", "--password", "wrong", path)
                self.assertEqual(code, 2)
                self.assertIn("wrong password", err)
                if entry["encryption"] == "full":
                    code, _, err = self.run_tool("info", path)
                    self.assertEqual(code, 2)
                    self.assertIn("nothing can be read without --password", err)
                else:
                    code, out, err = self.run_tool("extract", path, os.path.join(self.folder.name, "out-" + name))
                    self.assertEqual(code, 1, err)
                    self.assertIn("encrypted files skipped", err)
                    self.assertIn("0 files written", out)


class BuilderTables(unittest.TestCase):
    def test_builder_keeps_the_tables_the_official_builds_check(self):
        """OfficialBuilds checks the record sizes of the tool against the compiler, and the builder
        has to write the same records for the other tests to mean anything."""
        self.assertEqual(Layout._fields, inno.Layout._fields)
        self.assertEqual(LAYOUTS, inno.LAYOUTS)
        self.assertEqual(MODIFIED_LAYOUTS, inno.MODIFIED_LAYOUTS)
        self.assertEqual(HEADER_PASSWORD_TEST, inno.HEADER_PASSWORD_TEST)

    def test_official_builds_cover_every_format(self):
        """6.4.0 only appeared in a prerelease, so it is the one format no official compiler writes."""
        fixtures = official_fixtures().values()
        self.assertEqual(set(LAYOUTS) - {setup_format(entry) for entry in fixtures}, {"6.4.0"})
        encrypted = {setup_format(entry)[:3] for entry in fixtures if entry["password"]}
        self.assertEqual(encrypted, {"6.4", "6.5", "7.1"})


# Where build() puts the offset table, after the stub.
TABLE_AT = 120


def resource_program(data, stored, name=11111, types=(10,), languages=(0,)):
    """data as a PE file whose RT_RCDATA resource 11111 holds stored, which is how the loader finds its offset
    table. The headers go at the end, so every offset in the table stays where it was. name, types and
    languages change the resource directory."""
    pe = (len(data) + 0x1FF) & ~0x1FF
    rva = 0x1000

    def directory(entries):
        return struct.pack("<12xHH", 0, len(entries)) + b"".join(struct.pack("<II", *entry) for entry in entries)

    def size(count):
        return 16 + 8 * count

    # One directory of names and one of languages for each type, all of them pointing at the same data.
    step = size(1) + size(len(languages))
    leaf = size(len(types)) + step * len(types)
    resources = directory([(kind, 0x80000000 | size(len(types)) + step * index) for index, kind in enumerate(types)])
    for index in range(len(types)):
        at = size(len(types)) + step * index
        resources += directory([(name, 0x80000000 | at + size(1))])
        resources += directory([(language, leaf) for language in languages])
    resources += struct.pack("<IIII", rva + leaf + 16, len(stored), 0, 0) + stored

    optional = bytearray(224)
    struct.pack_into("<H", optional, 0, 0x10B)
    struct.pack_into("<II", optional, 32, 0x1000, 0x200)
    struct.pack_into("<I", optional, 92, 16)
    struct.pack_into("<II", optional, 112, rva, len(resources))
    headers = b"PE\0\0" + struct.pack("<HHIIIHH", 0x14C, 1, 0, 0, 0, len(optional), 0x102) + optional
    stored_size = (len(resources) + 0x1FF) & ~0x1FF
    headers += struct.pack("<8sIIII16x", b".rsrc", len(resources), rva, stored_size, pe + 0x200)
    program = bytearray(data.ljust(pe, b"\0") + headers.ljust(0x200, b"\0") + resources.ljust(stored_size, b"\0"))
    struct.pack_into("<I", program, 0x3C, pe)
    return bytes(program)


class OffsetTable(ToolCase):
    """The loader reads its offset table from resource 11111, so that's the one that counts."""

    def two_installers(self):
        """An installer that the search finds first and, after it, the data and table of the one that runs."""
        first = build(files=[FileSpec("{app}\\first.txt", b"first")])
        other = build(files=[FileSpec("{app}\\other.txt", b"other")])
        parsed = inno.parse_table(other[TABLE_AT:TABLE_AT + 64])[0]
        size = len(resource_program(first + other, bytes(64)))
        moved = table(2, len(first) + parsed.offset0, len(first) + parsed.offset1, total=size)
        return first + other, moved

    def assert_refused(self, data, message):
        code, out, err = self.run_tool("list", self.write(data))
        self.assertEqual((code, out), (2, ""), err)
        self.assertIn(message, err)

    def test_the_table_of_the_resource_is_the_one_read(self):
        data, stored = self.two_installers()
        path = self.write(resource_program(data, stored))
        code, out, err = self.run_tool("list", path)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("{app}\\other.txt", out)
        self.assertNotIn("first.txt", out)
        code, out, err = self.run_tool("info", path)
        self.assertEqual(code, 0, err)
        self.assertIn("which this installer doesn't use", out)

    def test_a_table_with_a_changed_id_is_reported(self):
        data, stored = self.two_installers()
        renamed = b"x" * 12 + stored[12:-4]
        code, out, err = self.run_tool("info", self.write(resource_program(data, renamed + struct.pack("<I", zlib.crc32(renamed)))))
        self.assertEqual(code, 0, err)
        self.assertIn("offset table\tthe ID was changed", out)

    def test_a_program_that_windows_reads_differently_is_refused(self):
        data, stored = self.two_installers()
        cases = [
            ("no offset table in resource 11111", resource_program(data, stored, name=11112)),
            ("checksum of the offset table in resource 11111 is wrong",
             resource_program(build(), stored[:-1] + bytes([stored[-1] ^ 1]))),
            ("isn't an offset table this tool knows", resource_program(data, stored[:44])),
            ("more than one language", resource_program(data, stored, languages=(1025, 1033))),
            ("isn't sorted", resource_program(data, stored, types=(16, 10))),
        ]
        for message, program in cases:
            with self.subTest(message):
                self.assert_refused(program, message)

    def test_a_file_without_pe_headers_is_searched_and_said_to_be(self):
        code, out, err = self.run_tool("list", self.write(build(files=[FileSpec("{app}\\a.txt", b"a")])))
        self.assertEqual(code, 0, err)
        self.assertIn("this file has no PE headers", err)
        self.assertIn("{app}\\a.txt", out)

    def test_the_version_gives_the_width_of_a_block_header(self):
        for version, wide in (("6.7.0", True), ("6.5.0", False)):
            with self.subTest(version=version):
                data = build(version, [FileSpec("{app}\\a.txt", b"a")])
                # The first block follows the version string and the encryption header.
                position = inno.parse_table(data[TABLE_AT:TABLE_AT + 64])[0].offset0 + 117
                end = position + (13 if wide else 9)
                stored, compressed = struct.unpack("<QB" if wide else "<IB", data[position + 4:end])
                header = struct.pack("<IB" if wide else "<QB", stored, compressed)
                changed = data[:position] + struct.pack("<I", zlib.crc32(header)) + header + data[end:]
                self.assert_refused(changed, "no valid block header")


class Compression(ToolCase):
    def test_each_method(self):
        program = code_like(150000)
        for method in METHODS:
            for solid in (True, False):
                with self.subTest(method=method, solid=solid):
                    files = [FileSpec("{app}\\a.exe", program, call_filter=True), FileSpec("{app}\\b.txt", b"second file")]
                    path = self.write(build("7.1.1", files, method=method, solid=solid), f"{method}-{solid}.exe")
                    out_dir = os.path.join(self.folder.name, f"out-{method}-{solid}")
                    code, out, err = self.run_tool("extract", path, out_dir)
                    self.assertEqual(code, 0, err + out)
                    with open(os.path.join(out_dir, "app", "a.exe"), "rb") as source:
                        self.assertEqual(source.read(), program)
                    with open(os.path.join(out_dir, "app", "b.txt"), "rb") as source:
                        self.assertEqual(source.read(), b"second file")

    def test_chunk_stored_inside_a_compressed_installer(self):
        files = [FileSpec("{app}\\photo.jpg", b"\xff\xd8" * 1000)]
        out, code, stdout, err = self.extract(build("7.1.1", files, unstored_chunk=True))
        self.assertEqual(code, 0, err + stdout)
        self.assertEqual(self.read("app", "photo.jpg"), b"\xff\xd8" * 1000)


class CallFilter(unittest.TestCase):
    def undo(self, data):
        buffer = bytearray()
        for base in range(0, len(data), 0x10000):
            block_data = bytearray(data[base:base + 0x10000])
            inno.undo_call_filter(block_data, base)
            buffer += block_data
        return bytes(buffer)

    def test_round_trip_across_blocks(self):
        for size in (0, 1, 4, 5, 6, 65535, 65536, 65537, 300000):
            with self.subTest(size=size):
                original = code_like(size)
                self.assertEqual(self.undo(apply_call_filter(original)), original)

    def test_known_values(self):
        # The CALL is at offset 0 and its operand at 1, so the address is 5.
        self.assertEqual(self.undo(b"\xE8\x15\x00\x00\x00\x90\x90\x90\x90\x90"),
                         b"\xE8\x10\x00\x00\x00\x90\x90\x90\x90\x90")

    def test_high_byte_flips_with_bit_23(self):
        original = b"\xE8\xF0\xFF\xFF\xFF" + bytes(8)
        filtered = apply_call_filter(original)
        self.assertEqual(filtered[4], 0x00)
        self.assertEqual(self.undo(filtered), original)

    def test_operands_with_other_high_bytes_stay(self):
        data = b"\xE8\x11\x22\x33\x44" + bytes(8)
        self.assertEqual(self.undo(data), data)

    def test_no_change_in_the_last_bytes_of_a_block(self):
        self.assertEqual(self.undo(b"\x90\xE8\x01\x00\x00"), b"\x90\xE8\x01\x00\x00")


class Destinations(ToolCase):
    def test_identical_destination_is_counted_once(self):
        files = [FileSpec("{app}\\a.txt", b"same"), FileSpec("{app}\\a.txt", b"same")]
        _, code, stdout, err = self.extract(build(files=files))
        self.assertEqual(code, 0, err)
        self.assertIn("1 files written", stdout)
        self.assertEqual(self.read("app", "a.txt"), b"same")

    def test_space_check_counts_each_destination(self):
        shared = FileSpec("{app}\\one.txt", b"hello")
        installer = inno.Installer(build(files=[shared, FileSpec("{app}\\two.txt", location=shared)]))
        out = os.path.join(self.folder.name, "out")
        args = argparse.Namespace(dir=out, only=None)
        with patch.object(inno.shutil, "disk_usage", return_value=SimpleNamespace(free=6)):
            with self.assertRaisesRegex(inno.InnoError, "claim 10 bytes"):
                inno.command_extract(installer, args)
        self.assertEqual(os.listdir(out), [])

    def test_a_destination_inside_too_many_folders(self):
        # With app, the first is inside 256 folders and the second inside 257.
        names = ["a\\" * 255 + "deep", "b\\" * 256 + "deeper", "near"]
        _, code, stdout, err = self.extract(build(files=[FileSpec("{app}\\" + name, name[-4:].encode()) for name in names]))
        self.assertEqual(code, 2, err)
        self.assertEqual(self.read("app", "near"), b"near")
        self.assertFalse(os.path.exists(os.path.join(self.folder.name, "out", "app", "b")))
        if "2 unwritable" in stdout and sys.platform == "win32":
            # Windows without long paths doesn't take the first one either.
            self.assertIn("2 files can't be written under their names", err)
        else:
            self.assertIn("2 files written", stdout)
            self.assertIn("1 files can't be written under their names, the first one because it's inside more than 256 "
                          "folders", err)
            self.assertEqual(self.read("app", *["a"] * 255, "deep"), b"deep")

    def test_folders_that_are_already_there_count(self):
        # With app, the file is inside 257 folders, and all of them are made before.
        made = os.path.join(self.folder.name, "out", "app", *["b"] * 256)
        try:
            os.makedirs(made)
        except OSError:
            self.skipTest("this system doesn't make a folder this deep")
        _, code, _, err = self.extract(build(files=[FileSpec("{app}\\" + "b\\" * 256 + "deeper", b"deep")]))
        self.assertEqual(code, 2, err)
        self.assertIn("inside more than 256 folders", err)
        self.assertEqual(os.listdir(made), [])

    def test_paths_stay_inside_the_output(self):
        files = [FileSpec("{app}\\..\\..\\..\\evil.txt", b"1"), FileSpec("C:\\Windows\\System32\\evil.dll", b"2"),
                 FileSpec("\\\\server\\share\\evil.txt", b"3"), FileSpec("/etc/evil", b"4"),
                 FileSpec("{app}\\sub/../../evil2.txt", b"5"), FileSpec("{code:Get|x}\\a?b*c.txt", b"6"),
                 FileSpec("{app}\\CON.txt", b"7"), FileSpec("{app}\\trailing. ", b"8"), FileSpec("...", b"9")]
        out, code, stdout, err = self.extract(build("7.1.1", files))
        self.assertEqual(code, 0, err + stdout)
        written = {}
        for root, _, names in os.walk(out):
            for name in names:
                with open(os.path.join(root, name), "rb") as source:
                    written[os.path.relpath(os.path.join(root, name), out).replace(os.sep, "/")] = source.read()
        self.assertEqual(len(written), len(files))
        self.assertEqual(written["app/evil.txt"], b"1")
        self.assertEqual(written["C_/Windows/System32/evil.dll"], b"2")
        self.assertEqual(written["server/share/evil.txt"], b"3")
        self.assertEqual(written["etc/evil"], b"4")
        self.assertEqual(written["app/sub/evil2.txt"], b"5")
        self.assertEqual(written["code_Get_x/a_b_c.txt"], b"6")
        self.assertEqual(written["app/_CON.txt"], b"7")
        self.assertEqual(written["app/trailing"], b"8")
        self.assertEqual(written["unnamed"], b"9")
        self.assertFalse(os.path.exists(os.path.join(self.folder.name, "evil.txt")))

    def test_symlink_in_the_output_cant_redirect_a_file(self):
        out = os.path.join(self.folder.name, "out")
        outside = os.path.join(self.folder.name, "outside")
        os.makedirs(out)
        os.makedirs(outside)
        try:
            os.symlink(outside, os.path.join(out, "app"), target_is_directory=True)
        except (OSError, NotImplementedError):
            self.skipTest("symlinks aren't available here")
        path = self.write(build("7.1.1", [FileSpec("{app}\\evil.txt", b"x")]))
        code, stdout, err = self.run_tool("extract", path, out)
        self.assertEqual(code, 2)
        self.assertIn("leaves the output directory", err)
        self.assertEqual(os.listdir(outside), [])

    def test_link_left_in_the_output_isnt_followed(self):
        out = os.path.join(self.folder.name, "out")
        victim = os.path.join(self.folder.name, "victim.txt")
        with open(victim, "wb") as output:
            output.write(b"untouched")
        os.makedirs(os.path.join(out, "app"))
        try:
            os.symlink(victim, os.path.join(out, "app", "a.txt.part"))
        except (OSError, NotImplementedError):
            self.skipTest("symlinks aren't available here")
        path = self.write(build("7.1.1", [FileSpec("{app}\\a.txt", b"data")]))
        code, stdout, err = self.run_tool("extract", path, out)
        self.assertEqual(code, 0, err + stdout)
        with open(victim, "rb") as source:
            self.assertEqual(source.read(), b"untouched")
        self.assertEqual(self.read("app", "a.txt"), b"data")

    def test_windows_device_names_are_renamed(self):
        for name in ("CON", "con.txt", "CONIN$", "CONOUT$.log", "COM0", "LPT9.dat", "COM\u00b9", "NUL .txt"):
            with self.subTest(name=name):
                self.assertEqual(inno.safe_relative("{app}\\" + name), os.path.join("app", "_" + name))
        self.assertEqual(inno.safe_relative("{app}\\CONSOLE.txt"), os.path.join("app", "CONSOLE.txt"))

    def test_variants_of_one_destination_are_all_kept(self):
        files = [FileSpec("{app}\\text.txt", b"english", language="english"),
                 FileSpec("{app}\\text.txt", b"german", language="german")]
        out, code, stdout, err = self.extract(build("7.1.1", files))
        self.assertEqual(code, 0, err + stdout)
        self.assertEqual(sorted([self.read("app", "text.txt"), self.read("app", "text.txt~2")]), [b"english", b"german"])

    def test_one_location_with_two_destinations(self):
        shared = FileSpec("{app}\\one.dll", b"shared bytes")
        files = [shared, FileSpec("{sys}\\two.dll", location=shared)]
        out, code, stdout, err = self.extract(build("7.1.1", files))
        self.assertEqual(code, 0, err + stdout)
        self.assertIn("2 files written", stdout)
        self.assertEqual(self.read("app", "one.dll"), b"shared bytes")
        self.assertEqual(self.read("sys", "two.dll"), b"shared bytes")

    def test_all_destinations_are_published_by_replacement(self):
        root = os.path.realpath(os.path.join(self.folder.name, "out"))
        first = os.path.join(root, "app", "one.txt")
        second = os.path.join(root, "app", "two.txt")
        os.makedirs(os.path.dirname(first))
        for target in (first, second):
            with open(target, "wb") as existing:
                existing.write(b"old data")
        shared = FileSpec("{app}\\one.txt", b"shared bytes")
        installer = inno.Installer(build(files=[shared, FileSpec("{app}\\two.txt", location=shared)]))
        args = argparse.Namespace(dir=root, only=None)
        with patch.object(inno.os, "replace", wraps=os.replace) as replace, contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(inno.command_extract(installer, args), 0)
        self.assertEqual([call.args[1] for call in replace.call_args_list], [first, second])
        self.assertEqual(self.read("app", "one.txt"), b"shared bytes")
        self.assertEqual(self.read("app", "two.txt"), b"shared bytes")

    def test_only_filters_by_destination(self):
        files = [FileSpec("{app}\\Keep.EXE", b"1"), FileSpec("{app}\\skip.txt", b"2"), FileSpec("{tmp}\\keep2.exe", b"3")]
        out, code, stdout, err = self.extract(build("7.1.1", files), "--only", "*.exe")
        self.assertEqual(code, 0, err + stdout)
        self.assertEqual(self.read("app", "Keep.EXE"), b"1")
        self.assertEqual(self.read("tmp", "keep2.exe"), b"3")
        self.assertFalse(os.path.exists(os.path.join(out, "app", "skip.txt")))

    def test_files_in_a_solid_chunk_can_be_skipped(self):
        files = [FileSpec("{app}\\first.bin", code_like(100000), call_filter=True),
                 FileSpec("{app}\\second.bin", code_like(100000, seed=2), call_filter=True)]
        out, code, stdout, err = self.extract(build("7.1.1", files), "--only", "*second*")
        self.assertEqual(code, 0, err + stdout)
        self.assertEqual(self.read("app", "second.bin"), code_like(100000, seed=2))


class Limits(unittest.TestCase):
    def setUp(self):
        original = inno.MAX_BLOCK
        inno.MAX_BLOCK = 4096
        self.addCleanup(setattr, inno, "MAX_BLOCK", original)

    def test_block_that_expands_too_far_is_refused(self):
        with self.assertRaisesRegex(inno.InnoError, "expands past"):
            inno.read_block(block(bytes(1 << 20), wide=True), 0)

    def test_block_at_the_limit_is_read(self):
        data = block(bytes(4096), wide=True)
        self.assertEqual(inno.read_block(data, 0), (bytes(4096), len(data)))

    def test_stored_block_uses_the_same_output_limit(self):
        data = block(bytes(4096), wide=True, compressed=False)
        self.assertEqual(inno.read_block(data, 0), (bytes(4096), len(data)))
        with self.assertRaisesRegex(inno.InnoError, "past 4096 bytes"):
            inno.read_block(block(bytes(4097), wide=True, compressed=False), 0)

    def test_lzma_input_is_streamed_in_crc_sized_pieces(self):
        plain = random.Random(0).randbytes(12000)
        data = block(plain, wide=True)
        decoder = lzma.LZMADecompressor(format=lzma.FORMAT_RAW, filters=[LZMA_FILTER])
        spy = Mock(wraps=decoder)
        type(spy).eof = property(lambda _: decoder.eof)
        type(spy).needs_input = property(lambda _: decoder.needs_input)
        with patch.object(inno, "MAX_BLOCK", len(plain)), patch.object(inno.lzma, "LZMADecompressor") as factory:
            factory.return_value = spy
            self.assertEqual(inno.read_block(data, 0), (plain, len(data)))
        sizes = [len(call.args[0]) for call in spy.decompress.call_args_list]
        self.assertGreater(len(sizes), 1)
        self.assertLessEqual(max(sizes), 4096)

    def test_dictionary_stays_under_the_ceiling(self):
        chunk = bytes(8) + b"zlb\x1a" + LZMA_PROPS[:1] + struct.pack("<I", 0xFFFFFFFF) + bytes(32)
        location = inno.Location(0, 0, 0, 8, 0, 16, len(chunk) - 12, b"", "sha256", False, False, True)
        original = inno.lzma_filter
        seen = []
        self.addCleanup(setattr, inno, "lzma_filter", original)
        inno.lzma_filter = lambda props, limit: seen.append(limit) or original(props, 4096)
        inno.ChunkStream(chunk, location, "lzma", 1 << 40)
        self.assertEqual(seen, [inno.MAX_DICTIONARY])


class Failures(ToolCase):
    def test_files_that_claim_more_than_the_free_space_are_refused(self):
        data = build("7.1.1", [FileSpec("{app}\\a.bin", b"x")], claimed_size=1 << 62)
        out, code, stdout, err = self.extract(data)
        self.assertEqual(code, 2)
        self.assertIn("claim", err)
        self.assertEqual([name for _, _, names in os.walk(out) for name in names], [])

    def test_negative_size_is_refused(self):
        data = build("7.1.1", [FileSpec("{app}\\a.bin", b"x")], claimed_size=-1)
        code, out, err = self.run_tool("list", self.write(data))
        self.assertEqual(code, 2)
        self.assertIn("negative", err)

    def test_hash_mismatch_keeps_nothing(self):
        out, code, stdout, err = self.extract(build("7.1.1", [FileSpec("{app}\\a.txt", b"data")], bad_digest=True))
        self.assertEqual(code, 1)
        self.assertIn("hash mismatch", err)
        self.assertIn("1 failed", stdout)
        self.assertEqual([name for _, _, names in os.walk(out) for name in names], [])

    def test_file_that_setup_doesnt_check_is_kept(self):
        # Setup.Install.pas skips the hash of an entry with dontverifychecksum, so the file that runs is this one.
        for version in ("5.5.7", "6.6.1", "6.7.0", "7.1.1"):
            with self.subTest(version=version):
                files = [FileSpec("{app}\\kept.exe", b"payload", dontverify=True), FileSpec("{app}\\gone.exe", b"other")]
                path = self.write(build(version, files, bad_digest=True, solid=False))
                code, out, err = self.run_tool("list", path)
                self.assertIn("{app}\\kept.exe\tflags=dontverifychecksum\n", out)
                self.assertNotIn("flags", out.splitlines()[1])
                target = os.path.join(self.folder.name, "out-" + version)
                code, out, err = self.run_tool("extract", path, target)
                self.assertEqual(code, 1)
                self.assertIn("1 files written", out)
                self.assertIn("2 failed, 1 kept with a wrong hash\n", out)
                self.assertRegex(err, r"hash mismatch, kept because Setup doesn't check it\t.*kept\.exe")
                self.assertRegex(err, r"hash mismatch, removed\t.*gone\.exe")
                kept = os.path.join(target, "app", "kept.exe")
                with open(kept, "rb") as source:
                    self.assertEqual(source.read(), b"payload")
                self.assertEqual(os.listdir(os.path.dirname(kept)), ["kept.exe"])

    def test_the_flag_counts_for_its_entry_and_not_for_the_data(self):
        checked = FileSpec("{app}\\checked.exe", b"payload")
        files = [checked, FileSpec("{tmp}\\unchecked.exe", dontverify=True, location=checked)]
        _, code, out, err = self.extract(build(files=files, bad_digest=True))
        self.assertEqual(code, 1)
        self.assertEqual(self.read("tmp", "unchecked.exe"), b"payload")
        self.assertFalse(os.path.exists(os.path.join(self.folder.name, "out", "app", "checked.exe")))
        self.assertIn("removed", err)
        self.assertIn("kept", err)

    def test_a_digest_that_setup_ignores_doesnt_hide_another_file(self):
        # Both claim the same digest, and Setup installs the second over the first.
        files = [FileSpec("{app}\\tool.exe", b"first", dontverify=True), FileSpec("{app}\\tool.exe", b"second", dontverify=True)]
        _, code, out, err = self.extract(build(files=files, bad_digest=True))
        self.assertEqual(code, 1)
        self.assertEqual(self.read("app", "tool.exe"), b"first")
        self.assertEqual(self.read("app", "tool.exe~2"), b"second")

    def test_encrypted_files_are_listed_but_not_extracted(self):
        path = self.write(build("7.1.1", [FileSpec("{app}\\a.txt", b"data")], encryption=1, encrypted_chunk=True))
        code, out, err = self.run_tool("info", path)
        self.assertEqual(code, 0, err)
        self.assertIn("encryption\tfiles", out)
        code, out, err = self.run_tool("list", path)
        self.assertEqual(code, 0, err)
        self.assertIn("{app}\\a.txt", out)
        code, out, err = self.run_tool("extract", path, os.path.join(self.folder.name, "out"))
        self.assertEqual(code, 1)
        self.assertIn("encrypted files skipped", err)

    def test_older_encrypted_files_come_from_the_location_flag(self):
        path = self.write(build("6.4.3", [FileSpec("{app}\\a.txt", b"data")], encrypted_chunk=True))
        code, out, err = self.run_tool("info", path)
        self.assertEqual(code, 0, err)
        self.assertIn("encryption\tfiles", out)

    def test_full_encryption_stops_with_a_reason(self):
        code, out, err = self.run_tool("info", self.write(build("7.1.1", encryption=2)))
        self.assertEqual(code, 2)
        self.assertIn("password", err)

    def test_external_data_is_refused_when_extracting(self):
        path = self.write(build("7.1.1", [FileSpec("{app}\\a.txt", b"data")], embedded=False))
        code, out, err = self.run_tool("info", path)
        self.assertEqual(code, 0, err)
        self.assertIn("embedded data\tno", out)
        code, out, err = self.run_tool("extract", path, os.path.join(self.folder.name, "out"))
        self.assertEqual(code, 2)
        self.assertIn("setup-1.bin", err)

    def replace_id(self, old, new):
        data = build("7.1.1", [FileSpec("{app}\\a.txt", b"x")])
        marker = f"Inno Setup Setup Data ({old})".encode()
        return data.replace(marker, f"Inno Setup Setup Data ({new})".encode().ljust(len(marker), b"\0"))

    def test_format_older_than_6_points_to_innoextract(self):
        code, out, err = self.run_tool("info", self.write(self.replace_id("7.1.1", "5.6.2")))
        self.assertEqual(code, 2)
        self.assertIn("innoextract", err)

    def test_ansi_build_of_5_5_7_points_to_innoextract(self):
        data = build("5.5.7", [FileSpec("{app}\\a.txt", b"x")]).replace(b"(5.5.7) (u)", b"(5.5.7)\0\0\0\0")
        code, out, err = self.run_tool("info", self.write(data))
        self.assertEqual(code, 2)
        self.assertIn("without Unicode", err)

    def test_format_newer_than_the_table_is_refused(self):
        code, out, err = self.run_tool("info", self.write(self.replace_id("7.1.1", "9.9.9")))
        self.assertEqual(code, 2)
        self.assertIn("isn't known", err)

    def test_not_an_installer(self):
        code, out, err = self.run_tool("info", self.write(b"MZ" + bytes(4096)))
        self.assertEqual(code, 2)
        self.assertIn("no Inno Setup offset table", err)

    def test_empty_file(self):
        code, out, err = self.run_tool("info", self.write(b""))
        self.assertEqual(code, 2)
        self.assertIn("empty", err)

    def test_corrupt_block_is_caught_by_the_crc(self):
        data = bytearray(build("7.1.1", [FileSpec("{app}\\a.txt", b"x")]))
        position = data.index(b"Inno Setup Setup Data") + 64 + 53 + 13 + 4 + 40
        data[position] ^= 0xFF
        code, out, err = self.run_tool("info", self.write(bytes(data)))
        self.assertEqual(code, 2)
        self.assertIn("bad CRC", err)

    def test_wrong_layout_is_reported_instead_of_garbage(self):
        data = build("6.5.0", [FileSpec("{app}\\a.txt", b"x")])
        # 6.5.2 reads the same strings but a longer header and location record.
        path = self.write(data.replace(b"Setup Data (6.5.0)", b"Setup Data (6.5.2)"))
        code, out, err = self.run_tool("info", path)
        self.assertEqual(code, 2)
        self.assertIn("inno-unpack:", err)


class Output(ToolCase):
    def test_info_accepts_more_than_256_wizard_images(self):
        bitmap = (struct.pack("<2sIHHI", b"BM", 58, 0, 0, 54)
                  + struct.pack("<IiiHHIIiiII", 40, 1, 1, 1, 24, 0, 4, 0, 0, 0, 0) + bytes(4))
        code, out, err = self.run_tool("info", self.write(build(wizard_images=[bitmap] * 257)))
        self.assertEqual(code, 0, err)
        self.assertIn("format\t7.1.1", out)

    def test_actions_show_registry_delete_flags(self):
        for version in ("6.7.0", "7.1.1"):
            with self.subTest(version=version):
                # Shared.Struct.pas puts roDeleteKey and roDeleteValue at bits 6 and 7.
                registry = [(0x80000001, 0, ["Software\\Key"], 0x40),
                            (0x80000001, 0, ["Software\\Key", "Value"], 0x80),
                            (0x80000001, 0, ["Software\\Plain"])]
                code, out, err = self.run_tool("actions", self.write(build(version, registry=registry)))
                self.assertEqual(code, 0, err)
                self.assertIn("subkey=Software\\Key\ttype=none\tflags=deletekey", out)
                self.assertIn("subkey=Software\\Key\tname=Value\ttype=none\tflags=deletevalue", out)
                self.assertIn("subkey=Software\\Plain\ttype=none\n", out)

    def test_actions_show_what_the_installer_does(self):
        files = [FileSpec("{sys}\\plugin.dll", b"dll", regserver=True),
                 FileSpec("{app}\\tool.zip", source="https://example.com/tool.zip", external=True)]
        data = build("7.1.1", files,
                     run=[(["{tmp}\\setup.exe", "/quiet", "{tmp}", "", "", "open", "", "", "", "", "IsWin64"], 1, 1 | 4)],
                     uninstall_run=[(["{app}\\clean.exe"], 0, 0)],
                     registry=[(0x80000001, 3, ["Software\\Run", "Start", "1"]), (1, 0, ["Software\\Auto"]),
                               (0x12345678, 99, ["Software\\Odd"])],
                     ini=[["{win}\\a.ini", "main", "key", "value"]],
                     delete=[(0, "{app}\\old.txt")],
                     icons=[["{group}\\Tool", "{app}\\tool.exe", "/run"]])
        code, out, err = self.run_tool("actions", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn("[Run]\nname={tmp}\\setup.exe\tparams=/quiet\tworkingdir={tmp}\tverb=open\t"
                      "flags=shellexec postinstall nowait\tcheck=IsWin64\n", out)
        self.assertIn("[UninstallRun]", out)
        self.assertIn("name={app}\\clean.exe", out)
        self.assertIn("root=HKCU\tsubkey=Software\\Run\tname=Start\ttype=dword\tdata=1", out)
        self.assertIn("root=HKA\tsubkey=Software\\Auto\ttype=none", out)
        self.assertIn("root=0x12345678\tsubkey=Software\\Odd\ttype=99", out)
        self.assertIn("file={win}\\a.ini\tsection=main\tkey=key\tvalue=value", out)
        self.assertIn("name={app}\\old.txt\ttype=files", out)
        self.assertIn("name={group}\\Tool\ttarget={app}\\tool.exe\tparams=/run", out)
        self.assertIn("[RegisterServer]", out)
        self.assertIn("dest={sys}\\plugin.dll", out)
        self.assertIn("[External]", out)
        self.assertIn("source=https://example.com/tool.zip\tdest={app}\\tool.zip", out)

    def test_flags_sit_after_the_bitness_only_where_it_exists(self):
        for version in ("6.7.0", "7.0.0.1", "7.0.0.3", "7.1.1"):
            with self.subTest(version=version):
                data = build(version, [FileSpec("{sys}\\a.dll", b"x", regserver=True)],
                             run=[(["a.exe"], 0, 1)])
                code, out, err = self.run_tool("actions", self.write(data, f"{version}.exe"))
                self.assertEqual(code, 0, err)
                self.assertIn("flags=shellexec", out)
                self.assertIn("dest={sys}\\a.dll", out)

    def test_actions_show_when_each_entry_applies(self):
        when = ["main", "extra", "german", "IsAdmin", "After", "Before"]
        shown = ("\tcomponents=main\ttasks=extra\tlanguages=german\tcheck=IsAdmin"
                 "\tbeforeinstall=Before\tafterinstall=After\n")
        for version in ("5.5.7", "6.1.0", "6.7.0", "7.1.1"):
            with self.subTest(version=version):
                data = build(version, dirs=[["{app}\\logs", *when], ["{app}\\plain"]],
                             icons=[["{group}\\Tool", "{app}\\tool.exe", "", "", "", "", *when]],
                             ini=[["{app}\\a.ini", "main", "key", "value", *when]])
                code, out, err = self.run_tool("actions", self.write(data))
                self.assertEqual(code, 0, err)
                self.assertIn("[Dirs]\nname={app}\\logs" + shown + "name={app}\\plain\n\n", out)
                self.assertIn("name={group}\\Tool\ttarget={app}\\tool.exe" + shown, out)
                self.assertIn("key=key\tvalue=value" + shown, out)

    def test_actions_show_when_a_deletion_applies(self):
        when = ["main", "extra", "german", "IsAdmin", "After", "Before"]
        shown = ("\tcomponents=main\ttasks=extra\tlanguages=german\tcheck=IsAdmin"
                 "\tbeforeinstall=Before\tafterinstall=After\n")
        data = build(delete=[(1, "{app}\\old", *when), (1, "{app}\\plain")])
        code, out, err = self.run_tool("actions", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn("name={app}\\old\ttype=filesandordirs" + shown, out)
        self.assertIn("name={app}\\plain\ttype=filesandordirs\n", out)

    def test_info_names_the_dlls_that_setup_loads(self):
        decompressor, arc4, seven_zip = b"MZ decompressor", b"MZ arc4", b"MZ 7-Zip"
        libraries = (decompressor, arc4, seven_zip)

        def line(name, data):
            return f"setup loads\t{name}, {len(data)} bytes, sha256:{hashlib.sha256(data).hexdigest()}"

        for version in LAYOUTS:
            numbers = tuple(map(int, version.split(".")))
            for method in ("lzma2", "zip", "bzip2"):
                with self.subTest(version=version, method=method):
                    old, new = numbers < (6, 4), numbers >= (6, 5)
                    data = build(version, [FileSpec("{app}\\a.txt", b"x")], method, arc4=old,
                                 libraries=(decompressor, arc4, seven_zip if new else b""))
                    code, out, err = self.run_tool("info", self.write(data))
                    self.assertEqual(code, 0, err)
                    expected = [line("_isdecmp.dll", decompressor)] if method != "lzma2" else []
                    expected += [line("_iscrypt.dll", arc4)] if old else []
                    expected += [line("_is7z.dll", seven_zip)] if new else []
                    self.assertEqual([item for item in out.splitlines() if item.startswith("setup loads")], expected)
        code, out, err = self.run_tool("info", self.write(build(libraries=libraries[:2] + (b"",))))
        self.assertNotIn("setup loads", out)

    def test_bytes_that_setup_doesnt_read_are_reported(self):
        code, out, err = self.run_tool("info", self.write(build(trailing=b"hidden")))
        self.assertEqual(code, 0, err)
        self.assertIn("6 bytes after the metadata, which Setup doesn't read", err)
        code, out, err = self.run_tool("info", self.write(build()))
        self.assertNotIn("after the metadata", err)

    def test_actions_show_the_procedure_that_reads_the_output(self):
        for version in ("7.0.0.1", "7.0.0.3", "7.1.1"):
            with self.subTest(version=version):
                data = build(version, run=[(["{app}\\tool.exe"] + [""] * 12 + ["ReadOutput"], 0, 0)])
                code, out, err = self.run_tool("actions", self.write(data))
                self.assertEqual(code, 0, err)
                self.assertIn("name={app}\\tool.exe\tonlog=ReadOutput\n", out)

    def test_images_that_dont_fit_are_refused(self):
        whole = inno.Installer._stream
        for count in (-2, 1 << 30):
            with self.subTest(count=count):
                reader = inno.Reader(struct.pack("<i", count) + bytes(64))
                with self.assertRaises(inno.InnoError):
                    inno.Installer._skip_images(SimpleNamespace(version="7.1.1", _stream=whole), reader)

    def test_control_characters_are_escaped(self):
        files = [FileSpec("{app}\\\x1b[31mred\tname\n.txt", b"x")]
        code, out, err = self.run_tool("list", self.write(build("7.1.1", files)))
        self.assertEqual(code, 0, err)
        self.assertNotIn("\x1b", out)
        self.assertIn("\\u001b[31mred\\tname\\n.txt", out)

    def test_list_shows_conditions(self):
        files = [FileSpec("{app}\\a.txt", b"x", language="german", check="IsAdmin")]
        code, out, err = self.run_tool("list", self.write(build("7.1.1", files)))
        self.assertEqual(code, 0, err)
        self.assertIn("{app}\\a.txt\tlanguages=german\tcheck=IsAdmin", out)

    def test_code_lists_imports_names_and_strings(self):
        script = (b"IFPS\x17\x00\x00\x00SHELLEXEC\x00\x00INITIALIZESETUP\x00" +
                  b"dll:kernel32.dll\x00GetTickCount\x00\x00" + b"class:TWIZARDFORM|BEVEL|\x00" +
                  "cmd.exe /c evil".encode("utf-16-le") + b"\x00\x00https://example.com/payload\x00")
        path = self.write(build("7.1.1", code=script))
        dump = os.path.join(self.folder.name, "script.bin")
        code, out, err = self.run_tool("code", path, "--dump", dump)
        self.assertEqual(code, 0, err)
        self.assertIn("dll:kernel32.dll GetTickCount", out)
        self.assertIn("class:TWIZARDFORM|BEVEL|", out)
        self.assertIn("SHELLEXEC", out)
        self.assertIn("INITIALIZESETUP", out)
        self.assertIn("cmd.exe /c evil", out)
        self.assertIn("https://example.com/payload", out)
        with open(dump, "rb") as source:
            self.assertEqual(source.read(), script)

    def test_code_that_isnt_a_compiled_script_gives_status_2(self):
        dump = os.path.join(self.folder.name, "script.bin")
        code, out, err = self.run_tool("code", self.write(build(code=b"XXXX cmd.exe /c evil")), "--dump", dump)
        self.assertEqual(code, 2, err)
        self.assertTrue(out.startswith("bytes\t20\n"), out)
        self.assertIn("not a compiled script", err)
        with open(dump, "rb") as source:
            self.assertEqual(source.read(), b"XXXX cmd.exe /c evil")

    def test_unpaired_surrogates_are_shown_by_number(self):
        data = build(files=[FileSpec("{app}\\a\ud800b.txt", b"1"), FileSpec("{app}\\\U0001f600.txt", b"2")])
        code, out, err = self.run_tool("list", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn("{app}\\a\\ud800b.txt\n", out)
        self.assertIn("{app}\\\U0001f600.txt\n", out)

    def test_code_absent(self):
        code, out, err = self.run_tool("code", self.write(build("7.1.1")))
        self.assertEqual(code, 0, err)
        self.assertIn("no [Code] section", out)


class Primitives(unittest.TestCase):
    def setUp(self):
        original = inno.xxhash
        inno.xxhash = None
        self.addCleanup(setattr, inno, "xxhash", original)

    def test_xxh32_in_plain_python_matches_the_published_values(self):
        for data, seed, expected in ((b"", 0, 0x02CC5D05), (b"a", 0, 0x550D7456), (b"abc", 0, 0x32D153FF),
                                     (b"Nobody inspects the spammish repetition", 0, 0xE2293B2F),
                                     (b"Nobody inspects the spammish repetition", 5, 0x7B35303B),
                                     (b"abc", 5, 0x5D255729), (bytes(range(256)) * 3, 0, 0xCDB946B1)):
            with self.subTest(size=len(data), seed=seed):
                self.assertEqual(inno.xxh32(data, seed), expected)

    def test_hchacha20_matches_the_xchacha_draft(self):
        # Section 2.2.1 of draft-irtf-cfrg-xchacha.
        key = bytes(range(32))
        nonce = bytes.fromhex("000000090000004a0000000031415927")
        core = inno.chacha_core(inno.CHACHA_CONSTANTS + struct.unpack("<8I4I", key + nonce))
        self.assertEqual(struct.pack("<8I", *core[:4], *core[12:]).hex(),
                         "82413b4227b27bfed30e42508a877d73a0f9e4d58a74a853c12ec41326d3ecdc")

    def test_xchacha20_matches_pycryptodome_and_keeps_its_place(self):
        # Output of PyCryptodome for this key and nonce.
        expected = bytes.fromhex("d9d1c952f53bb5926ebdd7d07aaebf7c04bd7b41bd10e3d167a17f1da688a598"
                                 "4ff41a8d93121bab7d7cf2967d4f4007833295019278177f027c618b31062e39"
                                 "7c73f9b0ff2e898287309d3fa66fbdc9")
        key, nonce = bytes(range(32)), bytes(range(100, 124))
        self.assertEqual(inno.XChaCha20(key, nonce)(bytes(80)), expected)
        stream = inno.XChaCha20(key, nonce)
        self.assertEqual(stream(bytes(5)) + stream(bytes(70)) + stream(bytes(5)), expected)

    def test_nonce_keeps_its_random_part(self):
        nonce = inno.nonce_for(BASE_NONCE, 0x1122334455, -1)
        expected = bytearray(BASE_NONCE)
        for index, value in enumerate((0x55, 0x44, 0x33, 0x22, 0x11)):
            expected[index] ^= value
        for index in range(8, 12):
            expected[index] ^= 0xFF
        self.assertEqual(nonce, bytes(expected))


class Completeness(ToolCase):
    """What a command can't show gives a status, and what the installer doesn't have or doesn't use gives a line in
    stderr. An ordinary installer gives neither."""

    def said(self, err):
        """The lines of stderr without the one about the PE headers, which the builder doesn't write."""
        return [line for line in err.splitlines() if "has no PE headers" not in line]

    def test_an_ordinary_installer_says_nothing(self):
        files = [FileSpec("{code:GetDir|x}\\a.txt", b"1"), FileSpec("{app}\\{code:Name}.dll", b"2"),
                 FileSpec("{app}\\a.txt", b"1"), FileSpec("{app}\\a.txt", b"1"), FileSpec("", uninstaller=True)]
        path = self.write(build(files=files, code=ifps([], [], b"\x09"), engine=b"MZ engine"))
        for args in (("info", path), ("list", path), ("actions", path), ("code", path), ("disasm", path),
                     ("engine", path, os.path.join(self.folder.name, "engine")),
                     ("extract", path, os.path.join(self.folder.name, "all")),
                     ("extract", path, os.path.join(self.folder.name, "some"), "--only", "*.dll", "--only", "*.txt")):
            with self.subTest(args[0]):
                code, out, err = self.run_tool(*args)
                self.assertEqual((code, self.said(err)), (0, []), out)

    def test_a_pattern_that_matches_nothing(self):
        data = build(files=[FileSpec("{app}\\a.txt", b"1"), FileSpec("{app}\\b.dll", external=True),
                            FileSpec("{uninstallexe}", uninstaller=True)])
        for patterns, expected, lines in ((["*.exe"], 1, ["no file matches *.exe"]),
                                          (["*.exe", "*uninst*"], 1, ["no file matches *.exe, *uninst*"]),
                                          (["*.exe", "*.TXT"], 0, ["no file matches *.exe"]),
                                          (["*.txt", "*.txt"], 0, []),
                                          (["*.exe", "*.exe"], 1, ["no file matches *.exe"]),
                                          (["*.dll"], 0, ["1 entries have no data in the installer"])):
            with self.subTest(patterns=patterns):
                args = [part for pattern in patterns for part in ("--only", pattern)]
                _, code, stdout, err = self.extract(data, *args)
                self.assertEqual(code, expected, err)
                self.assertIn(f"{sum(pattern.lower() == '*.txt' for pattern in set(patterns))} files written", stdout)
                self.assertEqual(len(self.said(err)), len(lines), err)
                for line in lines:
                    self.assertIn(f"inno-unpack: {line}", err)

    def test_files_from_outside_are_counted(self):
        files = [FileSpec("{app}\\a.txt", b"1"), FileSpec("{tmp}\\b.exe", source="https://example.com/b", external=True),
                 FileSpec("{tmp}\\c.exe", source="{src}\\c.exe", external=True)]
        _, code, stdout, err = self.extract(build(files=files))
        self.assertEqual(code, 0, err)
        self.assertEqual(len(self.said(err)), 1, err)
        self.assertIn("2 entries have no data in the installer", err)

    def test_data_without_an_entry_is_counted(self):
        data = build(files=[FileSpec("{app}\\a.txt", b"1"), FileSpec("{app}\\b.txt", b"hidden", index=0)])
        code, out, err = self.run_tool("list", self.write(data))
        self.assertEqual((code, len(self.said(err))), (0, 1), err)
        self.assertIn("1 stored files belong to no entry, so Setup doesn't install them and they aren't listed", err)

    def test_data_without_an_entry_isnt_extracted(self):
        data = build(files=[FileSpec("{app}\\a.txt", b"1"), FileSpec("{app}\\b.txt", b"hidden", index=0)])
        _, code, stdout, err = self.extract(data)
        self.assertEqual((code, len(self.said(err))), (0, 1), err)
        self.assertIn("1 stored files belong to no entry, so Setup doesn't install them and they aren't written", err)
        _, code, stdout, err = self.extract(data, "--only", "*a.txt")
        self.assertEqual((code, self.said(err)), (0, []))

    def test_changed_names_are_counted(self):
        names = ["con.txt", "x?.txt", "..\\c.txt", "same.txt", "same.txt", "fine.txt", "", "a{b.txt", "d\ud800"]
        _, code, stdout, err = self.extract(build(files=[
            FileSpec("{app}\\" + name if name else "", bytes([index])) for index, name in enumerate(names)]))
        self.assertEqual(code, 0, err)
        self.assertIn("9 files written", stdout)
        self.assertEqual(len(self.said(err)), 2, err)
        self.assertIn("1 files got a number after their name, because another file has the same one", err)
        self.assertIn("5 files got another name, because theirs isn't safe", err)
        self.assertEqual(self.read("app", "d\ufffd"), b"\x08")

    def test_a_name_inside_a_constant_isnt_changed(self):
        constants = ["{ini:{win}\\a.ini,S,K|{app}}\\a.txt", "{reg:HKLM\\Software\\{{1-2%7d_is1,Path|{pf}\\X}\\b.txt"]
        _, code, stdout, err = self.extract(build(files=[FileSpec(name, name.encode()) for name in constants]))
        self.assertEqual((code, self.said(err)), (0, []))
        files = [FileSpec("{app}\\{{a}.txt", b"1"), FileSpec("{app}\\{{b.txt", b"2")]
        _, code, stdout, err = self.extract(build(files=files))
        self.assertEqual((code, len(self.said(err))), (0, 1), err)
        self.assertIn("2 files got another name", err)

    def assert_added(self, data, expected):
        """Every command that shows files says how many bytes were added and where, or nothing."""
        path = self.write(data)
        for args in (("info", path), ("list", path), ("extract", path, os.path.join(self.folder.name, "out"))):
            with self.subTest(args[0]):
                code, out, err = self.run_tool(*args)
                self.assertEqual(code, 0, err)
                lines = [f"inno-unpack: {expected[0]} bytes come after the end of the installer, from {expected[1]:#x} on. "
                         "They aren't part of it or of its signature, and they aren't shown"] if expected else []
                self.assertEqual(self.said(err), lines)

    def test_what_was_added_after_the_end_is_counted(self):
        files = [FileSpec("{app}\\a.txt", b"1")]
        for version, engine in (("5.5.7", b""), ("5.5.7", b"MZ engine"), ("6.6.0", b"MZ engine"), ("7.1.1", b"MZ engine")):
            data = build(version, files, engine=engine)
            self.assert_added(data, None)
            self.assert_added(data + bytes(7), None)
            self.assert_added(data + b"\1", (1, len(data)))
            self.assert_added(data + bytes(8), (8, len(data)))
            self.assert_added(data + b"MZ" * 500, (1000, len(data)))
        # With --only, the output isn't about the whole file.
        _, code, _, err = self.extract(data + b"MZ" * 500, "--only", "*.txt")
        self.assertEqual((code, self.said(err)), (0, []))
        # A size in the table that covers what was added doesn't hide it.
        parsed = inno.parse_table(data[TABLE_AT:TABLE_AT + 64])[0]
        claim = table(2, *parsed[1:3], engine=parsed[3:6], total=len(data) + 1000)
        self.assert_added(data[:TABLE_AT] + claim + data[TABLE_AT + 64:] + b"MZ" * 500, (1000, len(data)))
        # Neither does the size of a file.
        with open(self.write(data + b"MZ" * 500), "rb") as source:
            installer = inno.Installer(inno.FileView(source))
            installer.locations = [each._replace(compressed_size=1 << 30) for each in installer.locations]
            self.assertEqual(installer.after_end(), (1000, len(data)))

    def signed(self, signature, before=b"", after=b"", size=None):
        """An installer with this certificate table, and where its own data ends."""
        installer = build(files=[FileSpec("{app}\\a.txt", b"1")])
        parsed = inno.parse_table(installer[TABLE_AT:TABLE_AT + 64])[0]
        end = len(resource_program(installer, bytes(64)))
        program = bytearray(resource_program(installer, table(2, *parsed[1:3], total=end)) + before)
        pe = struct.unpack_from("<I", program, 0x3C)[0]
        struct.pack_into("<II", program, pe + 24 + 128, len(program), len(signature) if size is None else size)
        return bytes(program) + signature + after, end

    def test_a_signature_is_not_something_added(self):
        def certificate(raw, padding=b""):
            entry = struct.pack("<IHH", 8 + len(raw) + len(padding), 0x200, 2) + raw + padding
            return entry + bytes(-len(entry) % 8)

        def der(raw, form=0x82):
            return bytes([0x30, form]) + len(raw).to_bytes(form - 0x80, "big") + raw

        plain = certificate(der(b"s" * 301))
        self.assert_added(self.signed(plain)[0], None)
        self.assert_added(self.signed(plain, before=bytes(5))[0], None)
        self.assert_added(self.signed(certificate(der(b"s" * 300, 0x83)) + plain)[0], None)
        data, end = self.signed(plain, after=b"MZ" * 50)
        self.assert_added(data, (100, end + len(plain)))
        data, end = self.signed(plain, before=b"MZ" * 50)
        self.assert_added(data, (100, end))
        data, end = self.signed(plain, before=b"MZ" * 50, after=b"MZ" * 10)
        self.assert_added(data, (120, end))
        # What looks like another signature but is outside the size of the table.
        data, end = self.signed(plain, after=plain, size=len(plain))
        self.assert_added(data, (len(plain), end + len(plain)))
        # A table that points into the installer doesn't make its own data something added.
        with open(self.write(self.signed(b"")[0]), "rb") as source, patch.object(inno, "signatures", return_value=[(8, 320)]):
            self.assertEqual(inno.Installer(inno.FileView(source)).after_end(), (0, None))
        # Inside the table, after the signature or in the place of one.
        data, end = self.signed(certificate(der(b"s" * 300), b"MZ" * 50))
        self.assert_added(data, (104, end + 312))  # with the alignment of the entry
        data, end = self.signed(b"MZ" * 500)
        self.assert_added(data, (1000, end))
        data, end = self.signed(certificate(b"MZ" * 496))
        self.assert_added(data, (1000, end))
        self.assert_added(self.signed(plain, size=1 << 31)[0], None)
        data, end = self.signed(plain, size=1 << 31, after=b"MZ" * 50)
        self.assert_added(data, (100, end + len(plain)))

    def test_where_a_signature_starts_and_ends(self):
        def entry(size=312, kind=2, tag=0x30, form=0x82, claim=300, padding=b""):
            digits = claim.to_bytes(max(form - 0x80, 0), "big")
            return (struct.pack("<IHHBB", size, 0x200, kind, tag, form) + digits).ljust(312, b"s") + padding

        def program(signatures, magic=0x10B, wide=0, directories=16, pos=256, size=None):
            data = bytearray(256)
            data[:2] = b"MZ"
            struct.pack_into("<I", data, 0x3C, 0x40)
            data[0x40:0x44] = b"PE\0\0"
            struct.pack_into("<H", data, 0x58, magic)
            struct.pack_into("<I", data, 0x58 + 92 + wide, directories)
            struct.pack_into("<II", data, 0x58 + 128 + wide, pos, len(signatures) if size is None else size)
            return bytes(data) + signatures

        one = [(256, 568)]
        for name, data, expected in (
                ("32 bits", program(entry()), one),
                ("64 bits", program(entry(), 0x20B, 16), one),
                ("five directories", program(entry(), directories=5), one),
                ("four directories", program(entry(), directories=4), []),
                ("no table", program(entry(), pos=0, size=568), []),
                ("four bytes of size", program(entry(form=0x84, claim=298)), one),
                ("five bytes of size", program(entry(form=0x85, claim=297)), []),
                ("size that isn't given", program(entry(form=0x80, claim=0)), []),
                ("another kind", program(entry(kind=1)), []),
                ("another tag", program(entry(tag=0x31)), []),
                ("larger than its entry", program(entry(size=304)), []),
                ("larger than the table", program(entry(), size=304), []),
                ("alignment", program(entry(claim=299)[:311] + b"\0"), one),
                ("something in the alignment", program(entry(claim=299)[:311] + b"\1"), [(256, 567)]),
                ("16 of them", program(entry() * 16), [(256 + 312 * n, 568 + 312 * n) for n in range(16)]),
                ("17 of them", program(entry() * 17), [(256 + 312 * n, 568 + 312 * n) for n in range(16)])):
            with self.subTest(name):
                self.assertEqual(list(inno.signatures(data)), expected)

    def test_a_name_the_system_refuses_doesnt_hide_the_others(self):
        names = ["a" * 300, "folder", "folder\\file", "last"]
        for solid in (True, False):
            with self.subTest(solid=solid):
                _, code, stdout, err = self.extract(build(files=[
                    FileSpec("{app}\\" + name, bytes([index]) * 9) for index, name in enumerate(names)], solid=solid))
                self.assertEqual(code, 2, err)
                self.assertIn("2 files written", stdout)
                self.assertIn(", 2 unwritable\n", stdout)
                self.assertEqual(len(self.said(err)), 1, err)
                self.assertIn("2 files can't be written under their names, the first one because", err)
                self.assertEqual([self.read("app", name) for name in ("folder", "last")], [b"\1" * 9, b"\3" * 9])
                self.assertEqual(os.listdir(os.path.join(self.folder.name, "out")), ["app"])

    def test_the_other_names_of_a_file_are_written_when_one_is_refused(self):
        first = FileSpec("{app}\\" + "a" * 300, b"x")
        files = [first, *(FileSpec("{app}\\" + name, b"x", location=first) for name in ("b", "c"))]
        _, code, stdout, err = self.extract(build(files=files))
        self.assertEqual(code, 2, err)
        self.assertIn("2 files written", stdout)
        self.assertEqual([self.read("app", name) for name in "bc"], [b"x", b"x"])
        modes = {os.stat(os.path.join(self.folder.name, "out", "app", name)).st_mode for name in "bc"}
        self.assertEqual(len(modes), 1)
        first = FileSpec("{app}\\folder", b"x")
        files = [first, *(FileSpec("{app}\\" + name, b"x", location=first) for name in ("folder\\a", "folder\\b"))]
        _, code, stdout, err = self.extract(build(files=files))
        self.assertEqual(code, 2, err)
        self.assertIn(", 2 unwritable\n", stdout)

    def test_a_folder_that_is_another_file_system(self):
        first = FileSpec("{app}\\a", b"x")
        data = build(files=[first, FileSpec("{app}\\b", b"x", location=first), FileSpec("{app}\\folder\\c", b"y")])
        replace = os.replace

        def refuse(source, target):
            if os.path.dirname(source) != os.path.dirname(target):
                raise OSError(errno.EXDEV, "EXDEV")
            replace(source, target)

        # In this process, because the change to os.replace doesn't reach another one.
        argv = ["inno-unpack", "extract", self.write(data), os.path.join(self.folder.name, "out")]
        with patch.object(inno.os, "replace", refuse), patch.object(sys, "argv", argv), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as err:
            code = inno.main()
        self.assertEqual((code or 0, self.said(err.getvalue())), (0, []))
        self.assertEqual([self.read("app", *name) for name in (("a",), ("b",), ("folder", "c"))], [b"x", b"x", b"y"])
        out = os.path.join(self.folder.name, "out")
        self.assertEqual([sorted(os.listdir(folder)) for folder in (out, os.path.join(out, "app"))],
                         [["app"], ["a", "b", "folder"]])

    def test_only_an_error_about_the_name_lets_the_others_be_written(self):
        location = SimpleNamespace(hash_name="", size=4, call_filter=False)
        replace = os.replace
        for error in ("ENAMETOOLONG", "ENOTDIR", "EISDIR", "EEXIST", "ENOTEMPTY", "EINVAL", "EACCES", "EPERM", "ENOSPC", "EIO"):
            with self.subTest(error), tempfile.TemporaryDirectory(dir=self.folder.name) as out:
                def refuse(source, target, number=getattr(errno, error)):
                    if target.endswith("bad"):
                        raise OSError(number, error)
                    replace(source, target)

                targets = [os.path.join(out, "app", name) for name in ("a", "bad", "c")]
                with patch.object(inno, "new_digest", return_value=None), patch.object(inno.os, "replace", refuse):
                    if error in ("ENOSPC", "EIO"):
                        with self.assertRaises(OSError):
                            inno.extract_location(io.BytesIO(b"data"), location, out, targets, set())
                    else:
                        _, written, errors = inno.extract_location(io.BytesIO(b"data"), location, out, targets, set())
                        self.assertEqual((written, len(errors)), ([targets[0], targets[2]], 1))
                self.assertEqual(os.listdir(out), ["app"])

    def test_half_of_a_pair_isnt_the_character_shown_in_its_place(self):
        files = [FileSpec("{app}\\" + name, name.encode("utf-8", "surrogatepass")) for name in ("a\ud800", "b\ufffd")]
        for name, pattern, written in (("character", "*\ufffd", ["b\ufffd"]), ("half", "*\\a?", ["a\ufffd"])):
            with self.subTest(name):
                out = os.path.join(self.folder.name, name)
                code, _, err = self.run_tool("extract", self.write(build(files=files)), out, "--only", pattern)
                self.assertEqual(code, 0, err)
                self.assertEqual(os.listdir(os.path.join(out, "app")), written)

    def test_a_file_that_was_already_there_is_told_apart(self):
        files = [FileSpec("{app}\\a.txt", b"new")]
        os.makedirs(os.path.join(self.folder.name, "out", "app"))
        target = os.path.join(self.folder.name, "out", "app", "a.txt")
        with open(target, "wb") as output:
            output.write(b"old")
        for changes, status in (({"bad_digest": True}, 1), ({"encrypted_chunk": True}, 1)):
            with self.subTest(changes):
                _, code, stdout, err = self.extract(build(files=files, **changes))
                self.assertEqual(code, status, err)
                self.assertIn("1 files that weren't written have the name of one that was already there", err)
                self.assertEqual(self.read("app", "a.txt"), b"old")
        _, code, stdout, err = self.extract(build(files=files))
        self.assertEqual((code, self.said(err)), (0, []))
        self.assertEqual(self.read("app", "a.txt"), b"new")

    def test_a_cut_installer_is_still_listed(self):
        # The table keeps the size in another place before 6.5.
        wholes = {version: build(version, [FileSpec("{app}\\a.bin", random.Random(1).randbytes(3000))])
                  for version in ("6.3.0", "7.1.1")}
        for version, command in ((version, command) for version in wholes for command in ("info", "list", "actions")):
            with self.subTest(version=version, command=command):
                whole = wholes[version]
                code, complete, err = self.run_tool(command, self.write(whole))
                self.assertEqual((code, self.said(err)), (0, []))
                for cut in (1, 1000):
                    code, out, err = self.run_tool(command, self.write(whole[:-cut]))
                    self.assertEqual((code, out), (0, complete), err)
                    self.assertEqual(len(self.said(err)), 1, err)
                    self.assertIn(f"it has {len(whole) - cut} of {len(whole)} bytes", err)

    def test_what_is_left_of_a_cut_installer_is_extracted(self):
        files = [FileSpec("{app}\\%d.bin" % index, random.Random(index).randbytes(3000)) for index in range(4)]
        for method, solid in ((method, solid) for method in METHODS for solid in (False, True)):
            with self.subTest(method=method, solid=solid):
                data = build(files=files, method=method, solid=solid)[:-4500]
                out_dir = os.path.join(self.folder.name, f"{method}-{solid}")
                code, stdout, err = self.run_tool("extract", self.write(data), out_dir)
                self.assertEqual(code, 2, err)
                # bzip2 gives a block of up to 900 KB whole or not at all.
                complete = 0 if (method, solid) == ("bzip2", True) else 2
                self.assertIn(f"{complete} files written", stdout)
                self.assertIn(f", {4 - complete} unreadable", stdout)
                self.assertIn(f"{4 - complete} files can't be read", err)
                self.assertEqual(len(self.said(err)), 2, err)
                self.assertEqual(sum(len(names) for _, _, names in os.walk(out_dir)), complete)

    def test_a_damaged_chunk_doesnt_hide_the_others(self):
        contents = [random.Random(index).randbytes(3000) for index in range(3)]
        files = [FileSpec("{app}\\%d.bin" % index, content) for index, content in enumerate(contents)]
        # Damage to the mark of the chunk, and to its data in the methods that notice it before the hash does.
        for method, skip in [(method, 0) for method in METHODS] + [(method, 4) for method in METHODS if method != "stored"]:
            with self.subTest(method=method, skip=skip):
                data = bytearray(build(files=files, method=method, solid=False))
                chunk = data.index(b"zlb\x1a", data.index(b"zlb\x1a") + 1) + skip
                data[chunk:chunk + 40] = b"\xff" * 40
                out_dir = os.path.join(self.folder.name, f"{method}-{skip}")
                code, stdout, err = self.run_tool("extract", self.write(bytes(data)), out_dir)
                self.assertEqual(code, 2, err)
                self.assertIn("2 files written", stdout)
                self.assertIn("1 files can't be read", err)
                for index in (0, 2):
                    with open(os.path.join(out_dir, "app", f"{index}.bin"), "rb") as source:
                        self.assertEqual(source.read(), contents[index])
                self.assertFalse(os.path.exists(os.path.join(out_dir, "app", "1.bin")))

    def test_unreadable_data_gives_status_2_even_with_a_wrong_hash(self):
        files = [FileSpec("{app}\\%d.bin" % index, bytes([index]) * 100) for index in range(3)]
        data = bytearray(build(files=files, method="stored", solid=False))
        first = data.index(b"zlb\x1a")
        data[first + 4] ^= 1
        data[first + 104] ^= 1
        _, code, stdout, err = self.extract(bytes(data[:-50]))
        self.assertEqual(code, 2, err)
        self.assertIn("0 files written", stdout)
        self.assertIn("1 failed, 2 unreadable", stdout)
        self.assertIn("2 files can't be read and weren't written, the first one because no chunk", err)

    def test_every_destination_of_shared_data_is_counted(self):
        shared = [FileSpec("{app}\\a.txt", b"x"), FileSpec("{app}\\b.txt", b"x", index=0),
                  FileSpec("{app}\\c.txt", b"x", index=0)]
        _, code, stdout, err = self.extract(build(files=shared, encrypted_chunk=True))
        self.assertEqual(code, 1, err)
        self.assertIn("0 files written", stdout)
        self.assertIn("3 encrypted files skipped", err)
        data = bytearray(build(files=shared, method="stored"))
        start = data.index(b"zlb\x1a") + 4
        data[start] ^= 1
        _, code, stdout, err = self.extract(bytes(data))
        self.assertEqual((code, err.count("hash mismatch, removed")), (1, 3), err)
        _, code, stdout, err = self.extract(bytes(data[:start]))
        self.assertEqual(code, 2, err)
        self.assertIn("3 files can't be read", err)
        self.assertIn(", 3 unreadable", stdout)

    def test_encrypted_files_are_counted_in_one_line(self):
        files = [FileSpec("{app}\\%d.txt" % index, b"x") for index in range(3)]
        for version, advice in (("7.1.1", "--password decrypts them"), ("6.3.0", "need innoextract")):
            with self.subTest(version=version):
                _, code, stdout, err = self.extract(build(version, files, encrypted_chunk=True, arc4=version == "6.3.0"))
                self.assertEqual(code, 1, err)
                self.assertEqual(len(self.said(err)), 1, err)
                self.assertIn("3 encrypted files skipped", err)
                self.assertIn(advice, err)


class Decryption(ToolCase):
    PASSWORD = "senha com espaço"
    # 6.4.0 only appeared in a prerelease, but its records match 6.4.0.1.
    VERSIONS = ("6.4.0", "6.4.0.1", "6.4.2", "6.4.3", "6.5.0", "6.6.1", "6.7.0", "7.1.1")

    def files(self):
        return [FileSpec("{app}\\a.exe", code_like(90000), call_filter=True), FileSpec("{app}\\b.txt", b"second file")]

    def test_each_format_with_the_right_password(self):
        for version in self.VERSIONS:
            for method, solid in (("lzma2", True), ("lzma", False), ("zip", True), ("stored", False)):
                with self.subTest(version=version, method=method, solid=solid):
                    data = build(version, self.files(), method=method, solid=solid, password=self.PASSWORD)
                    path = self.write(data, f"{version}-{method}-{solid}.exe")
                    out_dir = os.path.join(self.folder.name, f"out-{version}-{method}-{solid}")
                    code, out, err = self.run_tool("extract", path, out_dir, "--password", self.PASSWORD)
                    self.assertEqual(code, 0, err + out)
                    with open(os.path.join(out_dir, "app", "a.exe"), "rb") as source:
                        self.assertEqual(source.read(), code_like(90000))
                    with open(os.path.join(out_dir, "app", "b.txt"), "rb") as source:
                        self.assertEqual(source.read(), b"second file")

    def test_second_file_of_a_chunk_needs_the_stream_position(self):
        out, code, stdout, err = self.extract(build("7.1.1", self.files(), password=self.PASSWORD), "--only", "*b.txt",
                                              "--password", self.PASSWORD)
        self.assertEqual(code, 0, err + stdout)
        self.assertEqual(self.read("app", "b.txt"), b"second file")

    def test_wrong_password_stops_before_writing(self):
        out, code, stdout, err = self.extract(build("6.4.2", self.files(), password=self.PASSWORD), "--password", "nope")
        self.assertEqual(code, 2)
        self.assertIn("wrong password", err)
        self.assertFalse(os.path.exists(out))

    def test_without_a_password_the_files_are_skipped(self):
        out, code, stdout, err = self.extract(build("6.4.2", self.files(), password=self.PASSWORD))
        self.assertEqual(code, 1)
        self.assertIn("encrypted files skipped", err)

    def test_password_on_a_plain_installer_changes_nothing(self):
        out, code, stdout, err = self.extract(build("7.1.1", [FileSpec("{app}\\a.txt", b"x")]), "--password", "any")
        self.assertEqual(code, 0, err + stdout)
        self.assertEqual(self.read("app", "a.txt"), b"x")

    def test_arc4_formats_point_to_innoextract(self):
        data = build("6.3.0", [FileSpec("{app}\\a.txt", b"x")], encrypted_chunk=True)
        code, out, err = self.run_tool("info", self.write(data), "--password", "any")
        self.assertEqual(code, 2)
        self.assertIn("innoextract", err)

    def test_everything_encrypted(self):
        for version in ("6.5.0", "6.7.0", "7.1.1"):
            with self.subTest(version=version):
                data = build(version, self.files(), password=self.PASSWORD, encryption=2,
                             run=[(["{app}\\a.exe"], 0, 0)])
                path = self.write(data, f"full-{version}.exe")
                code, out, err = self.run_tool("info", path)
                self.assertEqual(code, 2)
                self.assertIn("--password", err)
                code, out, err = self.run_tool("list", path, "--password", "nope")
                self.assertEqual(code, 2)
                self.assertIn("wrong password", err)
                code, out, err = self.run_tool("actions", path, "--password", self.PASSWORD)
                self.assertEqual(code, 0, err)
                self.assertIn("name={app}\\a.exe", out)
                out_dir = os.path.join(self.folder.name, f"full-out-{version}")
                code, out, err = self.run_tool("extract", path, out_dir, "--password", self.PASSWORD)
                self.assertEqual(code, 0, err + out)
                with open(os.path.join(out_dir, "app", "a.exe"), "rb") as source:
                    self.assertEqual(source.read(), code_like(90000))


class ModifiedBuild(ToolCase):
    def files(self):
        return [FileSpec("{app}\\a.exe", code_like(90000), call_filter=True), FileSpec("{app}\\b.txt", b"second file")]

    def run_in_process(self, data, *rest):
        """Run extract here so the test can hide the xxhash module from the tool."""
        output = os.path.join(self.folder.name, "out")
        installer = inno.Installer(data, *rest)
        arguments = argparse.Namespace(dir=output, only=None)
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed), contextlib.redirect_stderr(printed):
            return inno.command_extract(installer, arguments), printed.getvalue()

    def test_is_reported(self):
        code, out, err = self.run_tool("info", self.write(build("6.4.2", self.files(), modified=True)))
        self.assertEqual(code, 0, err)
        self.assertIn("build\tmodified, XXH32 checksums instead of CRC32", out)

    def test_official_builds_say_nothing(self):
        code, out, err = self.run_tool("info", self.write(build("6.4.2", self.files())))
        self.assertEqual(code, 0, err)
        self.assertNotIn("modified", out)

    def test_each_compression_is_read_through_its_own_enum(self):
        original = inno.xxhash
        inno.xxhash = None
        self.addCleanup(setattr, inno, "xxhash", original)
        for method in MODIFIED_METHODS:
            with self.subTest(method=method):
                data = build("6.4.2", self.files(), method=method, modified=True)
                installer = inno.Installer(data)
                self.assertEqual(installer.compression, method)
                self.assertEqual(installer.locations[1].hash_name, "xxh128")

    @unittest.skipUnless(xxhash, "needs xxhash")
    def test_digests_are_checked_with_xxh128(self):
        out, code, stdout, err = self.extract(build("6.4.2", self.files(), modified=True))
        self.assertEqual(code, 0, err + stdout)
        self.assertEqual(self.read("app", "a.exe"), code_like(90000))

    @unittest.skipUnless(xxhash, "needs xxhash")
    def test_list_prints_the_digest_as_xxhash_does(self):
        data = build("6.4.2", [FileSpec("{app}\\a.txt", b"data")], modified=True)
        code, out, err = self.run_tool("list", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn(f"xxh128:{xxhash.xxh128(b'data').hexdigest()}", out)

    @unittest.skipUnless(xxhash, "needs xxhash")
    def test_bad_digest_is_caught(self):
        out, code, stdout, err = self.extract(build("6.4.2", self.files(), modified=True, bad_digest=True))
        self.assertEqual(code, 1)
        self.assertIn("hash mismatch", err)

    def test_without_xxhash_files_are_written_but_flagged(self):
        original = inno.xxhash
        inno.xxhash = None
        self.addCleanup(setattr, inno, "xxhash", original)
        code, printed = self.run_in_process(build("6.4.2", self.files(), modified=True))
        self.assertEqual(code, 1)
        self.assertIn("2 not verified", printed)
        self.assertEqual(self.read("app", "b.txt"), b"second file")

    def test_password_goes_through_blake2b_and_only_half_counts(self):
        data = build("6.4.2", self.files(), modified=True, password="Abc0")
        original = inno.xxhash
        inno.xxhash = None
        self.addCleanup(setattr, inno, "xxhash", original)
        for password in ("Abc0", "Abc7", "Ab99"):
            with self.subTest(password=password):
                self.assertIsNotNone(inno.Installer(data, password).key)
        with self.assertRaisesRegex(inno.InnoError, "wrong password"):
            inno.Installer(data, "Zzz0")
        code, printed = self.run_in_process(data, "Abc0")
        self.assertEqual(code, 1)
        self.assertEqual(self.read("app", "a.exe"), code_like(90000))

    def test_unknown_version_of_the_fork_is_refused(self):
        data = bytearray(build("6.4.2", self.files(), modified=True))
        marker = data.index(b"Inno Setup Setup Data (6.4.2)")
        data[marker:marker + 29] = b"Inno Setup Setup Data (6.4.3)"
        code, out, err = self.run_tool("info", self.write(bytes(data)))
        self.assertEqual(code, 2)
        self.assertIn("modified build of format 6.4.3 isn't known", err)

    def test_other_checksum_is_named_as_a_modified_build(self):
        data = bytearray(build("6.4.2", self.files()))
        position = data.rindex(LDR_ID) + 40
        data[position] ^= 0xFF
        code, out, err = self.run_tool("info", self.write(bytes(data)))
        self.assertEqual(code, 2)
        self.assertIn("modified build of Inno Setup", err)
        self.assertNotIn("isn't an Inno Setup", err)


def limits(minimum=(0, 0), below=(0, 0)):
    """Two TSetupVersionData, MinVersion and OnlyBelowVersion, each with a version of Windows as major and minor,
    and no version of Windows 9x or service pack."""
    return b"".join(struct.pack("<IIH", 0, major << 24 | minor << 16, 0) for major, minor in (minimum, below))


class Hooks(ToolCase):
    """The code that runs with an entry, the versions of Windows it is limited to and the dontcopy flag."""

    def lines(self, command, data):
        code, out, err = self.run_tool(command, self.write(data))
        self.assertEqual(code, 0, err)
        return out.split("\n")

    def test_list_shows_them_for_a_file(self):
        for version in ("6.0.0", "7.1.1"):
            with self.subTest(version=version):
                data = build(version, [
                    FileSpec("{tmp}\\a.dll", b"a", after="Patch", before="Prepare", dontcopy=True,
                             versions=limits((10, 0), (11, 0))),
                    FileSpec("{app}\\b.txt", b"b", versions=limits((6, 1))),
                    FileSpec("{app}\\c.txt", b"c")], versions=limits((6, 1)))
                first, second, third = [line for line in self.lines("list", data) if "{" in line]
                self.assertIn("\tbeforeinstall=Prepare\tafterinstall=Patch\tminversion=10.0\tonlybelowversion=11.0"
                              "\tflags=dontcopy", first)
                # The limit of the whole installer is copied into each entry, so only a different one is shown.
                self.assertNotIn("version=", second)
                self.assertIn("minversion=any", third)

    def test_actions_shows_them_for_the_other_entries(self):
        hook = ["AfterIt", "BeforeIt"]
        data = build(
            run=[(["run.exe", "", "", "", "", "", "", "", "", "", "", "AfterRun", "BeforeRun"], 0, 0)],
            registry=[(0x80000002, 1, ["Key", "Value", "data", "", "", "", "", "AfterReg", "BeforeReg"])],
            ini=[["a.ini", "s", "k", "v", "", "", "", "", "AfterIni", "BeforeIni"]],
            delete=[(0, "old", "", "", "", "", *hook)],
            icons=[["name", "target", "", "", "", "", "", "", "", "", "AfterIcon", "BeforeIcon"]])
        out = "\n".join(self.lines("actions", data))
        for before, after in (("BeforeRun", "AfterRun"), ("BeforeReg", "AfterReg"), ("BeforeIni", "AfterIni"),
                              ("BeforeIt", "AfterIt"), ("BeforeIcon", "AfterIcon")):
            with self.subTest(before):
                self.assertIn(f"beforeinstall={before}\tafterinstall={after}", out)

    def test_info_shows_the_versions_of_the_whole_installer(self):
        out = self.lines("info", build(versions=limits((6, 1), (10, 0))))
        self.assertIn("min version\tWindows 6.1", out)
        self.assertIn("only below version\tWindows 10.0", out)


class Malformed(ToolCase):
    """A malformed installer ends with one line and status 2, not with a traceback."""

    def assert_one_line(self, command, data, message, *args):
        code, _, err = self.run_tool(command, self.write(data), *args)
        self.assertEqual(code, 2, err)
        self.assertNotIn("Traceback", err)
        self.assertIn(message, err)

    def test_a_format_that_is_not_a_version_number(self):
        data = build().replace(b"Setup Data (7.1.1)", b"Setup Data (7..1) ")
        self.assert_one_line("list", data, "isn't a version number")

    def test_a_cut_encryption_header(self):
        data = build()
        cut = data[:data.index(b"Inno Setup Setup Data") + 64 + 10]
        self.assert_one_line("list", cut, "bad CRC in the encryption header")

    def test_a_file_that_points_to_a_location_that_does_not_exist(self):
        for index in (99, -5):
            with self.subTest(index=index):
                data = build(files=[FileSpec("{app}\\a.txt", b"a", index=index)])
                self.assert_one_line("list", data, "which doesn't exist")

    def test_a_chunk_without_the_lzma_properties(self):
        for method in ("lzma", "lzma2"):
            with self.subTest(method=method):
                with patch(__name__ + ".compress", lambda data, method: b""):
                    data = build(files=[FileSpec("{app}\\a.txt", b"a")], method=method)
                out = os.path.join(self.folder.name, "out-" + method)
                self.assert_one_line("extract", data, "incomplete LZMA properties", out)

    def test_an_offset_past_63_bits_makes_a_nonce(self):
        self.assertEqual(len(inno.nonce_for(BASE_NONCE, 1 << 63, 0)), len(BASE_NONCE))

    def test_an_engine_cut_after_its_pe_signature(self):
        engine = b"MZ" + bytes(0x3A) + struct.pack("<I", 0x40) + b"PE\0\0"
        data = build("6.4.2", engine=engine)
        installer = SimpleNamespace(view=data, table=inno.parse_table(data[TABLE_AT:TABLE_AT + 64])[0],
                                    checksum=zlib.crc32, wide=False)
        with self.assertRaisesRegex(inno.InnoError, "isn't a Windows program"):
            inno.engine_is_64bit(installer)

    def test_disasm_reads_on_when_the_engine_does_not_decompress(self):
        data = build("7.0.0.1", code=ifps([script_type(9)], [], b"\x09"), engine=b"MZ engine")
        position = len(data) - len(block(b"MZ engine", True))
        piece = LZMA_PROPS + b"\xff" * 32
        header = struct.pack("<QB", len(piece) + 4, 1)
        broken = struct.pack("<I", zlib.crc32(header)) + header + struct.pack("<I", zlib.crc32(piece)) + piece
        code, out, err = self.run_tool("disasm", self.write(data[:position] + broken))
        self.assertEqual(code, 0, err)
        self.assertIn("\tret", out)
        self.assertIn("the engine of this file can't be read", err)

    def test_disasm_of_a_script_without_a_main(self):
        script = bytearray(ifps([script_type(9)], [], b"\x09"))
        struct.pack_into("<I", script, 20, 0xFFFFFFFF)
        code, out, err = self.run_tool("disasm", self.write(build(code=bytes(script))))
        self.assertEqual(code, 0, err)
        self.assertIn("main is absent", out)


class HostileSizes(ToolCase):
    """A hostile installer can't make the tool use memory and time without bound. The tests lower the limits instead of
    building files that reach them."""

    def assert_refused(self, message, call, *args):
        with contextlib.redirect_stdout(io.StringIO()), self.assertRaisesRegex(inno.InnoError, message):
            call(*args)

    def test_more_entries_than_an_installer_has_are_refused(self):
        data = build(files=[FileSpec(f"{{app}}\\{number}.txt", b"text") for number in range(3)])
        for limit in ("MAX_ENTRIES", "MAX_CHECKED_ENTRIES"):
            with self.subTest(limit=limit), patch.object(inno, limit, 2, create=True):
                self.assert_refused("entries are more than an installer has", inno.Installer, data)

    def test_the_tables_that_no_command_prints_are_checked_and_not_kept(self):
        data = build(messages=5)
        with patch.object(inno, "Entry", side_effect=inno.Entry) as made, \
                patch.object(inno, "MAX_ENTRIES", 2, create=True):
            installer = inno.Installer(data)
        self.assertEqual(made.call_count, 2)  # the header and the language
        self.assertEqual(installer.counts["messages"], 5)

    def test_files_that_overlap_in_a_chunk_are_refused_past_a_limit(self):
        args = SimpleNamespace(dir=os.path.join(self.folder.name, "out"), only=None)
        for repeated in (0, 1):
            with self.subTest(repeated=repeated):
                installer = inno.Installer(build(files=[FileSpec(f"{{app}}\\{number}.txt", b"text") for number in range(3)]))
                installer.locations[2] = installer.locations[repeated]._replace(index=2)
                with patch.object(inno, "MAX_REOPENED", 0, create=True):
                    self.assert_refused("too many files overlap in one chunk", inno.command_extract, installer, args)

    def test_files_that_disagree_on_their_chunk_are_refused(self):
        args = SimpleNamespace(dir=os.path.join(self.folder.name, "out"), only=None)
        for change in ({"first_slice": 1}, {"last_slice": 1}, {"compressed_size": 1}, {"compressed": False}):
            with self.subTest(change):
                installer = inno.Installer(build(files=[FileSpec(f"{{app}}\\{number}.txt", b"text") for number in range(3)]))
                installer.locations[1] = installer.locations[1]._replace(**change)
                self.assert_refused("don't agree on how it is stored", inno.command_extract, installer, args)

    def test_many_table_ids_dont_make_the_search_read_the_file_again(self):
        path = self.write(LDR_ID * 5000)
        read = []
        get = inno.FileView.__getitem__

        def counted(view, part):
            piece = get(view, part)
            read.append(len(piece))
            return piece

        with open(path, "rb") as source, patch.object(inno.FileView, "__getitem__", counted):
            self.assertEqual(list(inno.search_tables(inno.FileView(source))), [])
        # The file once and the 64 bytes of a table at each ID.
        self.assertLessEqual(sum(read), (len(LDR_ID) + 64) * 5000)

    def test_a_table_that_crosses_two_windows_is_found_once(self):
        for before in (1, len(LDR_ID) - 1, len(LDR_ID), 0):
            with self.subTest(before=before):
                position = (1 << 20) - before
                data = bytes(position) + table(2, 0, 0) + bytes(1 << 20)
                self.assertEqual([found for found, _ in inno.search_tables(data)], [position])

    def test_procedures_that_share_one_body_stop_the_listing(self):
        script = ifps([], [], b"\x09" * 1000, additional=[(f"P{number}".encode(), b"") for number in range(9)],
                      shared=True)
        code, out, err = self.run_tool("disasm", self.write(build(code=script)))
        self.assertEqual(code, 2, err)
        self.assertIn("the procedures overlap, the listing stops here", err)
        self.assertLess(out.count("[Procedure "), 10)

    def test_a_script_larger_than_the_limit_is_refused(self):
        installer = SimpleNamespace(code=ifps([], [], b"\x09"), code_is_64bit=False)
        args = SimpleNamespace(dump=None, proc=None)
        with patch.object(inno, "MAX_SCRIPT", 16, create=True):
            for command in (inno.command_code, inno.command_disasm):
                with self.subTest(command=command.__name__):
                    self.assert_refused("is larger than any this tool reads", command, installer, args)

    def test_a_file_that_shrinks_while_it_is_read_ends_with_status_2(self):
        path = self.write(build(files=[FileSpec("{app}\\data.bin", random.Random(1).randbytes(1 << 20))]))
        out = os.path.join(self.folder.name, "out")
        # The file loses its end at the first read of a file, in a process of its own, since a tool that maps the
        # file dies of SIGBUS there.
        script = """if True:
            import importlib.machinery, importlib.util, os, sys
            loader = importlib.machinery.SourceFileLoader("inno_unpack", sys.argv[1])
            inno = importlib.util.module_from_spec(importlib.util.spec_from_loader("inno_unpack", loader))
            loader.exec_module(inno)
            path, out, read = sys.argv[2], sys.argv[3], inno.ChunkStream.read

            def shrink(stream, size):
                os.truncate(path, 100)
                return read(stream, size)

            inno.ChunkStream.read = shrink
            sys.argv = ["inno-unpack", "extract", path, out]
            sys.exit(inno.main())
        """
        done = subprocess.run([sys.executable, "-c", script, TOOL, path, out], capture_output=True, text=True,
                              timeout=120)
        self.assertEqual(done.returncode, 2, done.stderr)
        # The builder writes no PE headers, which is warned about before the read.
        self.assertEqual(done.stderr.splitlines()[1:], ["inno-unpack: the file shrank while it was being read"])
        self.assertEqual([name for _, _, names in os.walk(out) for name in names], [])


class Engine(ToolCase):
    # More than 64 KiB, because the engine is filtered as one piece and data files aren't.
    PROGRAM = code_like(200000)

    def test_is_written_with_the_filter_undone(self):
        for version, modified in (("6.4.2", False), ("6.4.2", True), ("6.7.0", False), ("7.1.1", False)):
            with self.subTest(version=version, modified=modified):
                path = self.write(build(version, engine=self.PROGRAM, modified=modified), f"{version}-{modified}.exe")
                target = os.path.join(self.folder.name, f"engine-{version}-{modified}.bin")
                code, out, err = self.run_tool("engine", path, target)
                self.assertEqual(code, 0, err)
                self.assertIn("checksum\tmatches", out)
                self.assertIn(hashlib.sha256(self.PROGRAM).hexdigest(), out)
                with open(target, "rb") as source:
                    self.assertEqual(source.read(), self.PROGRAM)

    def test_mismatch_writes_nothing(self):
        data = build("6.4.2", engine=self.PROGRAM)
        # Change the expected checksum and fix the table so that it stays valid.
        position = data.rindex(LDR_ID)
        table_bytes = bytearray(data[position:position + 40])
        table_bytes[28] ^= 0xFF
        fixed = bytes(table_bytes) + struct.pack("<I", zlib.crc32(bytes(table_bytes)))
        target = os.path.join(self.folder.name, "engine.bin")
        code, out, err = self.run_tool("engine", self.write(data[:position] + fixed + data[position + 44:]), target)
        self.assertEqual(code, 2)
        self.assertIn("checksum\tdiffers", out)
        self.assertFalse(os.path.exists(target))


class Disassembly(ToolCase):
    def test_x64_extended_preserves_alignment(self):
        body = b"\x02" + constant(0, struct.pack("<d", 1.25)) + b"\x09"
        data = build(code=ifps([script_type(9)], [], body), code64=True)
        code, out, err = self.run_tool("disasm", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn("\tpush #1.25", out)
        self.assertIn("\tret", out)
        self.assertNotIn("can't decode", out)

    def test_extended_follows_the_engine_in_the_7_0_0_1_previews(self):
        # The previews don't mark 64-bit code in the setup header. The engine they embed runs it.
        def engine(machine):
            return b"MZ" + bytes(0x3A) + struct.pack("<I", 0x40) + b"PE\0\0" + struct.pack("<H", machine) + bytes(64)

        ten_bytes = (b"\x02" + constant(0, bytes(8) + b"\xff\x3f") + b"\x09", "#0000000000000000ff3f")
        eight_bytes = (b"\x02" + constant(0, struct.pack("<d", 1.25)) + b"\x09", "#1.25")
        for machine, (body, shown) in ((0x8664, eight_bytes), (0x14C, ten_bytes)):
            with self.subTest(machine=machine):
                data = build("7.0.0.1", code=ifps([script_type(9)], [], body), engine=engine(machine))
                code, out, err = self.run_tool("disasm", self.write(data))
                self.assertEqual(code, 0, err)
                self.assertIn(f"\tpush {shown}\n", out)
                self.assertIn("\tret", out)
        code, out, err = self.run_tool("disasm", self.write(build("7.0.0.1", code=ifps([script_type(9)], [], eight_bytes[0]))))
        self.assertEqual(code, 2, err)
        self.assertIn("the engine of this file can't be read", out)

    def test_number_constants_use_the_pascal_script_types(self):
        for kind, raw, value in ((2, b"\xff", "-1"), (4, struct.pack("<h", -123), "-123"),
                                 (5, struct.pack("<I", 0xffffffff), "4294967295"),
                                 (24, struct.pack("<q", 12345), "1.2345"),
                                 (29, struct.pack("<Q", 1 << 63), "9223372036854775808")):
            with self.subTest(kind=kind):
                body = b"\x02" + constant(0, raw) + b"\x09"
                data = build(code=ifps([script_type(kind)], [], body))
                code, out, err = self.run_tool("disasm", self.write(data))
                self.assertEqual(code, 0, err)
                self.assertIn(f"\tpush #{value}\n", out)
                self.assertIn("\tret", out)

    TYPES = [script_type(1), script_type(6), script_type(28, "!TEXT"), script_type(6, "COUNT")]
    EXTERNALS = [("SHELLEXEC", b"\x01\x00"), ("", b"dll:kernel32.dll\x00GetTickCount\x00\x00"),
                 ("", b"class:TWIZARDFORM|NEXTBUTTON|\x01")]
    BODY = (b"\x00" + bytes([0]) + struct.pack("<I", 0x60000001) + wide_constant(2, "https://example.com/\x1b[31m") +
            b"\x0b" + struct.pack("<I", 1) +                        # pushtype
            b"\x05" + struct.pack("<I", 1) +                        # call the DLL import
            b"\x05" + struct.pack("<I", 0) +                        # call SHELLEXEC
            b"\x05" + struct.pack("<I", 2) +                        # call the class method
            b"\x08" + struct.pack("<i", 1) + bytes([0]) + struct.pack("<I", 0x60000001) +  # ifnot
            b"\x09")

    def compiled(self, body=None):
        return ifps(self.TYPES, self.EXTERNALS, self.BODY if body is None else body, global_types=(2,))

    def test_class_and_interface_imports_show_only_their_names(self):
        # class: ends its name at the second |, and intf: holds the number of the method in binary.
        externals = [("", b"class:TFORM|CAPTION@|\x01\x00!"), ("", b"intf:." + struct.pack("<I", 7) + b"\x00")]
        code, out, err = self.run_tool("disasm", self.write(build("7.1.1", code=ifps([], externals, b"\x09"))))
        self.assertEqual(code, 0, err)
        section = out[out.index("[External]"):out.index("\n\n", out.index("[External]"))]
        self.assertEqual(section.split("\n")[1:], ["0\tclass:TFORM|CAPTION@|", "1\tintf:method 7"])

    def test_code_and_disasm_name_every_import_alike(self):
        # The scan of code reads each kind by its layout, so it names every import as disasm does,
        # the number of an interface method included, whatever its bytes are.
        externals = [("", b"dll:k\xc3\xa9rnel.dll\x00WinExec\x00\x01"), ("", b"class:TFORM|CAPTION@|\x01\x00!"),
                     ("", b"intf:." + struct.pack("<I", 3) + b"\x00"), ("", b"intf:." + struct.pack("<I", 0x0A00) + b"\x00")]
        path = self.write(build("7.1.1", code=ifps([], externals, b"\x09")))
        code, out, err = self.run_tool("disasm", path)
        self.assertEqual(code, 0, err)
        listed = [line.split("\t", 1)[1] for line in out[out.index("[External]"):].split("\n\n")[0].split("\n")[1:]]
        self.assertEqual(listed, ["dll:k\u00e9rnel.dll WinExec", "class:TFORM|CAPTION@|", "intf:method 3", "intf:method 2560"])
        code, out, err = self.run_tool("code", path)
        self.assertEqual(code, 0, err)
        self.assertEqual(out[out.index("[Imports]"):].split("\n\n")[0].split("\n")[1:], sorted(listed))

    def test_code_keeps_binary_interface_declarations_out_of_strings(self):
        externals = [("", b"intf:." + struct.pack("<I", n) + b"\x00") for n in (3, 0x41424344)]
        body = b"\x02" + constant(0, blob(b"sample/intf:.ABCD.txt")) + b"\x09"
        path = self.write(build("7.1.1", code=ifps([script_type(10)], externals, body)))
        code, out, err = self.run_tool("code", path)
        self.assertEqual(code, 0, err)
        self.assertIn("\nintf:method 3\n", out)
        self.assertEqual(out.split("[Strings]\n", 1)[1].splitlines(), ["sample/intf:.ABCD.txt", ""])

    def test_code_keeps_interface_like_literals_with_or_without_imports(self):
        literals = [b"intf:.A", b"intf:.ABCD"]
        body = b"".join(b"\x02" + constant(0, blob(value)) + b"\x04" for value in literals) + b"\x09"
        declaration = ("", b"intf:.ABCD\x00")
        for externals in ([], [declaration]):
            with self.subTest(has_import=bool(externals)):
                path = self.write(build("7.1.1", code=ifps([script_type(10)], externals, body)))
                code, out, err = self.run_tool("code", path)
                self.assertEqual(code, 0, err)
                self.assertIn("[Strings]\n", out)
                self.assertEqual(out.split("[Strings]\n", 1)[1].splitlines(), ["intf:.A", "intf:.ABCD", ""])
                if externals:
                    self.assertIn("[Imports]\nintf:method 1145258561\n\n", out)
                else:
                    self.assertNotIn("[Imports]", out)
                code, out, err = self.run_tool("disasm", path)
                self.assertEqual(code, 0, err)
                self.assertIn('push #"intf:.A"\n', out)
                self.assertIn('push #"intf:.ABCD"\n', out)

    def test_code_keeps_interface_like_text_when_the_procedure_table_cannot_be_read(self):
        short_header = b"IFPS" + bytes(4) + b"intf:.ABCD"
        declaration = b"intf:.ABCD\0"
        overlap = bytearray(ifps([], [("", declaration)], b"\x09"))
        declaration_at = overlap.index(declaration)
        struct.pack_into("<I", overlap, declaration_at + len(declaration) + 1, declaration_at)
        for code in (short_header, bytes(overlap)):
            with self.subTest(length=len(code)):
                status, out, err = self.run_tool("code", self.write(build("7.1.1", code=code)))
                self.assertEqual(status, 0, err)
                self.assertNotIn("[Imports]", out)
                self.assertIn("[Strings]\nintf:.ABCD\n", out)

    def test_code_uses_interface_declarations_only_with_valid_procedure_ranges(self):
        declaration = b"intf:.ABCD\0"
        template = ifps([], [("", declaration)], b"\x09", additional=[(b"NEXT", b"\x09")])
        # Both bodies have one byte. Mutate the second record to check that one invalid procedure
        # prevents the table from being used even when the other body is valid.
        fields = template.index(b"NEXT") - 12
        length = len(template)
        cases = [
            ("ends at EOF", length - 1, 1, True),
            ("zero size", length - 1, 0, False),
            ("empty at EOF", length, 0, False),
            ("starts at EOF", length, 1, False),
            ("starts past EOF", length + 1, 1, False),
            ("ends past EOF", length - 1, 2, False),
            ("negative offset", 0xFFFFFFFF, 1, False),
            ("negative size", length - 1, 0xFFFFFFFF, False),
            ("overlaps metadata", template.index(declaration), 1, False),
        ]
        for name, offset, size, valid in cases:
            with self.subTest(name=name):
                code = bytearray(template)
                struct.pack_into("<II", code, fields, offset, size)
                status, out, err = self.run_tool("code", self.write(build("7.1.1", code=bytes(code))))
                self.assertEqual(status, 0, err)
                if valid:
                    self.assertIn("[Imports]\nintf:method 1145258561\n", out)
                    self.assertNotIn("[Strings]", out)
                else:
                    self.assertNotIn("[Imports]", out)
                    self.assertIn("[Strings]\nintf:.ABCD\n", out)

    def test_code_checks_the_build_and_main_procedure_before_using_the_table(self):
        template = ifps([], [("", b"intf:.ABCD\0")], b"\x09")
        for build_number, main, valid in ((12, 1, True), (23, 0xFFFFFFFF, True),
                                          (11, 1, False), (24, 1, False), (23, 2, False)):
            with self.subTest(build=build_number, main=main):
                code = bytearray(template)
                struct.pack_into("<I", code, 4, build_number)
                struct.pack_into("<I", code, 20, main)
                status, out, err = self.run_tool("code", self.write(build("7.1.1", code=bytes(code))))
                self.assertEqual(status, 0, err)
                self.assertEqual("[Imports]\nintf:method 1145258561\n" in out, valid)
                self.assertEqual("[Strings]\nintf:.ABCD\n" in out, not valid)

    def test_lists_what_the_script_can_reach(self):
        code, out, err = self.run_tool("disasm", self.write(build("7.1.1", code=self.compiled())))
        self.assertEqual(code, 0, err)
        section = out[out.index("[External]"):out.index("[Variables]")]
        self.assertIn("0\tSHELLEXEC", section)
        self.assertIn("1\tdll:kernel32.dll GetTickCount", section)
        self.assertIn("2\tclass:TWIZARDFORM|NEXTBUTTON|", section)
        self.assertNotIn("MAIN", section)

    def test_procedure_shows_calls_by_name_and_escapes_strings(self):
        code, out, err = self.run_tool("disasm", self.write(build("7.1.1", code=self.compiled())))
        self.assertEqual(code, 0, err)
        self.assertIn("[Procedure 3]\tMAIN", out)
        self.assertIn('L1 := #"https://example.com/\\u001b[31m"', out)
        self.assertIn("pushtype s32", out)
        self.assertIn("call dll:kernel32.dll GetTickCount", out)
        self.assertIn("call SHELLEXEC", out)
        self.assertIn("ifnot L1 goto", out)
        self.assertIn("\tret", out)
        self.assertNotIn("\x1b", out)
        self.assertNotIn("can't decode", out)

    def test_bad_opcode_stops_that_procedure_only(self):
        script = ifps([], [], b"\x09\x63\x09", additional=[(b"NEXT", b"\x09")])
        path = self.write(build(code=script))
        code, out, err = self.run_tool("disasm", path)
        self.assertEqual(code, 2, err)
        self.assertIn("can't decode further: opcode 99 isn't known", out)
        self.assertIn("\tret", out.split("[Procedure 1]\tNEXT")[1])
        code, out, err = self.run_tool("disasm", path, "--proc", "next")
        self.assertEqual(code, 0, err)
        self.assertIn("\tret", out)

    def test_jump_into_an_instruction_is_reported(self):
        def disasm(body):
            return self.run_tool("disasm", self.write(build(code=ifps([], [], body))))

        push = b"\x02\x00" + struct.pack("<I", 9)
        for distance in (0, len(push), len(push) + 1, -5):
            with self.subTest(distance=distance):
                code, out, err = disasm(b"\x06" + struct.pack("<i", distance) + push + b"\x09")
                self.assertEqual(code, 0, err)
        for distance in (1, len(push) - 1, -1):
            with self.subTest(distance=distance):
                code, out, err = disasm(b"\x06" + struct.pack("<i", distance) + push + b"\x09")
                self.assertEqual(code, 2, err)
                self.assertIn("inside another instruction", out)
                self.assertIn("\tret", out)
        # A handler of pushexception counts from the end of its instruction, and -1 is no handler.
        for handler, expected in ((0, 0), (len(push), 0), (1, 2), (-2, 2)):
            for position in range(4):
                with self.subTest(handler=handler, position=position):
                    handlers = [handler if index == position else -1 for index in range(4)]
                    code, out, err = disasm(b"\x13" + struct.pack("<4i", *handlers) + push + b"\x09")
                    self.assertEqual(code, expected, err)

    def test_call_outside_the_table_is_reported(self):
        body = b"\x05" + struct.pack("<I", 9999)
        code, out, err = self.run_tool("disasm", self.write(build("7.1.1", code=self.compiled(body))))
        self.assertEqual(code, 2, err)
        self.assertIn("procedure 9999, which doesn't exist", out)

    def test_truncated_instruction_doesnt_run_past_the_end(self):
        script = ifps([], [], b"\x05\x01", additional=[(b"NEXT", b"\x00\x00\x00\x09")])
        code, out, err = self.run_tool("disasm", self.write(build(code=script)), "--proc", "main")
        self.assertEqual(code, 2, err)
        self.assertIn("can't decode further", out)
        self.assertNotIn("\tcall ", out)

    def test_proc_picks_one_procedure_and_refuses_an_unknown_one(self):
        path = self.write(build("7.1.1", code=self.compiled()))
        code, out, err = self.run_tool("disasm", path, "--proc", "main")
        self.assertEqual(code, 0, err)
        self.assertIn("MAIN", out)
        code, out, err = self.run_tool("disasm", path, "--proc", "other")
        self.assertEqual(code, 2)
        self.assertIn("no procedure named other", err)

    def test_a_script_that_isnt_understood_in_full_gives_status_2(self):
        def disasm(body, build_number=23, types=()):
            script = bytearray(ifps(types, [], body))
            struct.pack_into("<I", script, 4, build_number)
            return self.run_tool("disasm", self.write(build(code=bytes(script))))

        value = b"\x00" + struct.pack("<I", 0)
        for body, shown in ((b"\x01\x63" + value * 2 + b"\x09", "G0 op_99= G0"),
                            (b"\x0c\x4d" + value * 3 + b"\x09", "G0 := G0 op_77 G0"),
                            (b"\x0b" + struct.pack("<I", 88) + b"\x09", "pushtype type_88")):
            with self.subTest(shown=shown):
                code, out, err = disasm(body, types=[script_type(5)])
                self.assertEqual(code, 2, err)
                self.assertIn(shown, out)
                self.assertIn("\tret", out)
                self.assertIn("1 operators or types aren't known", err)
        # Setup refuses these types when it loads the script, even if no instruction uses them.
        for kind in (script_type(30), script_type(127, "NAMED")):
            for body in (b"\x0b" + struct.pack("<I", 1) + b"\x09", b"\x09"):
                with self.subTest(kind=kind, body=body):
                    code, out, err = disasm(body, types=[script_type(5), kind])
                    self.assertEqual(code, 2, err)
                    self.assertIn("\tret", out)
                    self.assertIn("1 operators or types aren't known", err)
        for number, expected in ((11, 2), (12, 0), (23, 0), (24, 2)):
            with self.subTest(build=number):
                code, out, err = disasm(b"\x09", number)
                self.assertEqual(code, expected, err)
                self.assertIn("\tret", out)
                self.assertEqual("only runs scripts of builds 12 to 23" in err, bool(expected), err)

    def test_unpaired_surrogates_of_a_script_are_shown_by_number(self):
        raw = "a\ud800b".encode("utf-16-le", "surrogatepass")
        value = b"\x00" + struct.pack("<I", 0)
        body = b"\x00" + value + constant(1, struct.pack("<I", 3) + raw) + b"\x00" + value + constant(2, raw[2:4]) + b"\x09"
        script = ifps([script_type(5), script_type(28), script_type(20)], [], body)
        code, out, err = self.run_tool("disasm", self.write(build(code=script)))
        self.assertEqual(code, 0, err)
        self.assertIn('G0 := #"a\\ud800b"\n', out)
        self.assertIn("G0 := #'\\\\ud800'\n", out)

    def test_absurd_counts_are_refused(self):
        script = b"IFPS" + struct.pack("<IIIIII", 23, 1 << 30, 0, 0, 0, 0)
        code, out, err = self.run_tool("disasm", self.write(build("7.1.1", code=script)))
        self.assertEqual(code, 2)
        self.assertIn("entry counts make no sense", err)

    def test_script_of_another_kind_is_refused(self):
        code, out, err = self.run_tool("disasm", self.write(build("7.1.1", code=b"not a script")))
        self.assertEqual(code, 2)
        self.assertIn("not a compiled script", err)

    def test_no_script(self):
        code, out, err = self.run_tool("disasm", self.write(build("7.1.1")))
        self.assertEqual(code, 0, err)
        self.assertIn("no [Code] section", out)


if __name__ == "__main__":
    unittest.main()
