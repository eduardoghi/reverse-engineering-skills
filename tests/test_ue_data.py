"""Tests for bin/ue-locres and bin/ue-save.

Most tests build their files here. The layouts follow what CUE4Parse reads,
locres versions 0 to 3 and GVAS saves with and without the custom version
block, the property GUID byte and the inner tag of struct arrays, which gives
the bytes of all the items.

EngineLocres and GvasSaves read .locres files and saves copied without changes
from other repositories into fixtures/ue, whose README.md says what is known
about where each one comes from. The expected values come from those
repositories, not from the tools. Run with
`python3 -m unittest discover -s tests`.
"""
import datetime
import glob
import hashlib
import json
import os
import signal
import struct
import subprocess
import sys
import tempfile
import time
import unittest
import zlib

from tools import python_tool

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
LOCRES_MAGIC = struct.pack("<4I", 0x7574140E, 0xFC034A67, 0x9D90154A, 0x1B7F37C3)
ENTRIES = [("", "door_title", "Old Door"), ("", "door_hint", "Push\tthe door\nslowly"), ("UI", "greeting", "Olá")]


def fstring(text):
    """An FString, UTF-16 when the text isn't plain ASCII, as Unreal writes it."""
    if not text:
        return struct.pack("<i", 0)
    if text.isascii():
        raw = text.encode() + b"\0"
        return struct.pack("<i", len(raw)) + raw
    raw = text.encode("utf-16-le") + b"\0\0"
    return struct.pack("<i", -(len(raw) // 2)) + raw


def locres(version):
    namespaces = {}
    for ns, key, text in ENTRIES:
        namespaces.setdefault(ns, []).append((key, text))
    texts = [text for _, _, text in ENTRIES]
    body = b""
    if version >= 2:
        body += struct.pack("<I", len(ENTRIES))
    body += struct.pack("<I", len(namespaces))
    for ns, keys in namespaces.items():
        body += (struct.pack("<I", 0x1234) if version >= 2 else b"") + fstring(ns) + struct.pack("<I", len(keys))
        for key, text in keys:
            body += (struct.pack("<I", 0x5678) if version >= 2 else b"") + fstring(key) + struct.pack("<I", 0x9ABC)
            body += struct.pack("<i", texts.index(text)) if version >= 1 else fstring(text)
    if version == 0:
        return body
    head = LOCRES_MAGIC + bytes([version])
    table_offset = len(head) + 8 + len(body)
    table = struct.pack("<I", len(texts)) + b"".join(
        fstring(t) + (struct.pack("<i", 1) if version >= 2 else b"") for t in texts)
    return head + struct.pack("<q", table_offset) + body + table


TICKS = int((datetime.datetime(2026, 10, 24, 21, 37, 26) - datetime.datetime(1, 1, 1)).total_seconds()) * 10_000_000


class Gvas:
    """Builds a GVAS file for one layout."""

    def __init__(self, package, custom_versions, inner_array_tag):
        self.package = package
        self.custom_versions = custom_versions
        self.inner_array_tag = inner_array_tag

    def tag(self, name, kind, value, extra=b"", size=None, index=0):
        guid = b"\0" if self.package >= 503 else b""
        size = len(value) if size is None else size
        return fstring(name) + fstring(kind) + struct.pack("<ii", size, index) + extra + guid + value

    def struct_tag(self, name, struct_name, value, size=None):
        return self.tag(name, "StructProperty", value, fstring(struct_name) + b"\0" * 16, size)

    def bool_tag(self, name, value):
        guid = b"\0" if self.package >= 503 else b""
        return fstring(name) + fstring("BoolProperty") + struct.pack("<ii", 0, 0) + bytes([value]) + guid

    def props(self):
        item = lambda key, n: (self.tag("Key", "NameProperty", fstring(key)) + self.tag("Count", "IntProperty", struct.pack("<i", n))
                               + fstring("None"))
        items = item("Doors", 3) + item("Keys", 1)
        array = struct.pack("<i", 2)
        if self.inner_array_tag:
            # The inner tag gives the bytes of all the items, as Unreal writes it.
            array += self.struct_tag("Records", "Record", b"", size=len(items))
        array += items
        return (self.tag("SaveSlot", "StrProperty", fstring("slot1"))
                + self.tag("Score", "IntProperty", struct.pack("<i", 42))
                + self.bool_tag("Hard", 1)
                + self.struct_tag("SavedAt", "DateTime", struct.pack("<q", TICKS))
                + self.struct_tag("Where", "Vector", struct.pack("<3f", 1.5, -2.0, 3.0))
                + self.tag("Maps", "ArrayProperty", struct.pack("<i", 2) + fstring("Town") + fstring("Lake"), fstring("NameProperty"))
                + self.tag("Records", "ArrayProperty", array, fstring("StructProperty"))
                + self.struct_tag("Player", "PlayerData", self.tag("Health", "FloatProperty", struct.pack("<f", 0.5)) + fstring("None"))
                + fstring("None") + struct.pack("<i", 0))

    def head(self, save_version=None, ue5=None, engine=(4, 27, 2), class_name="/Script/Game.MySave_C"):
        """The header up to the class name. ue5 adds a UE5 package version, which needs save version 3."""
        version = save_version if save_version is not None else 3 if ue5 else 2 if self.custom_versions else 1
        head = b"GVAS" + struct.pack("<ii", version, self.package) + (struct.pack("<i", ue5) if ue5 else b"")
        head += struct.pack("<HHHI", *engine, 0) + fstring("++UE4+Release-4.27")
        if self.custom_versions:
            head += struct.pack("<ii", 3, 2) + (b"\x11" * 16 + struct.pack("<i", 5)) + (b"\x22" * 16 + struct.pack("<i", 9))
        return head + fstring(class_name)

    def build(self):
        return self.head() + self.props()


def chunked(data, block=64, prefix=b"SAVE"):
    """Unreal's compressed chunk format with zlib blocks, after a game header."""
    blocks = [data[i:i + block] for i in range(0, len(data), block)]
    packed = [zlib.compress(b) for b in blocks]
    out = struct.pack("<QQQQ", 0x9E2A83C1, block, sum(map(len, packed)), len(data))
    out += b"".join(struct.pack("<QQ", len(c), len(u)) for c, u in zip(packed, blocks))
    return prefix + out + b"".join(packed)


def run(script, *args):
    env = dict(os.environ, PYTHONIOENCODING="utf-8")
    r = subprocess.run([sys.executable, python_tool(script), *args], capture_output=True, env=env, timeout=60)
    # Windows writes text-mode output with CRLF.
    return (r.returncode, r.stdout.decode("utf-8").replace("\r\n", "\n"),
            r.stderr.decode("utf-8").replace("\r\n", "\n"))


class Files(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def write(self, name, data):
        path = os.path.join(self.tmp.name, name)
        with open(path, "wb") as fh:
            fh.write(data)
        return path

    def ok(self, script, *args):
        code, out, err = run(script, *args)
        self.assertEqual(code, 0, err)
        return out


class LocresTest(Files):
    EXPECTED = "\tdoor_title\tOld Door\n\tdoor_hint\tPush\\tthe door\\nslowly\nUI\tgreeting\tOlá\n"

    def test_every_version(self):
        for version in (0, 1, 2, 3):
            with self.subTest(version=version):
                self.assertEqual(self.ok("ue-locres", self.write(f"v{version}.locres", locres(version))), self.EXPECTED)

    def test_version_says_which_one_runs(self):
        self.assertRegex(self.ok("ue-locres", "--version"), r"\Aue-locres (\(Python\)|[0-9.]+ \(Rust\))\n\Z")

    def test_filter_on_key_or_text(self):
        path = self.write("f.locres", locres(1))
        self.assertEqual(self.ok("ue-locres", path, "OLÁ", "title"),
                         "\tdoor_title\tOld Door\nUI\tgreeting\tOlá\n")

    def test_case_does_not_matter_in_the_middle_of_a_word_either(self):
        path = self.write("sigma.locres", locres(3).replace(fstring("Olá"), fstring("ΚΟΣΜΟΣ")))
        for text in ("ΚΟΣ", "κος", "κοσ", "σμος"):
            with self.subTest(text):
                self.assertEqual(self.ok("ue-locres", path, text), "UI\tgreeting\tΚΟΣΜΟΣ\n")

    def test_a_text_that_is_not_unicode_is_refused(self):
        # On Linux this is how Python holds the byte E9, which isn't UTF-8 on its own.
        code, out, err = run("ue-locres", self.write("f.locres", locres(1)), "door", "\udce9")
        self.assertEqual((code, out), (2, ""))
        self.assertIn("a text to look for isn't valid Unicode: \\udce9", err)

    def test_bytes_after_the_end(self):
        code, out, err = run("ue-locres", self.write("zeros.locres", bytes(4096)))
        self.assertEqual((code, out), (1, ""))
        self.assertIn("4092 bytes are left", err)
        for version in (1, 2, 3):
            with self.subTest(version=version):
                code, out, err = run("ue-locres", self.write("more.locres", locres(version) + b"extra"))
                self.assertEqual((code, out), (0, self.EXPECTED))
                self.assertIn("5 bytes after the end of the data are ignored", err)

    def test_entries_past_the_text_table_are_named_up_to_a_limit(self):
        entries = b"".join(struct.pack("<I", 1) + fstring(f"k{i}") + struct.pack("<Ii", 0, 9) for i in range(25))
        body = struct.pack("<III", 25, 1, 0) + fstring("") + struct.pack("<I", 25) + entries
        head = LOCRES_MAGIC + b"\x02"
        data = head + struct.pack("<q", len(head) + 8 + len(body)) + body + struct.pack("<I", 0)
        code, out, err = run("ue-locres", self.write("astray.locres", data))
        self.assertEqual((code, out.count("\n")), (1, 25), err)
        self.assertEqual(err.count("points past the text table"), 20)
        self.assertIn("25 entries point past the text table, and only the first 20 are named", err)

    def index_of_greeting(self, data, index):
        entry = fstring("greeting") + struct.pack("<I", 0x9ABC)
        self.assertEqual(data.count(entry + struct.pack("<i", 2)), 1)
        return data.replace(entry + struct.pack("<i", 2), entry + struct.pack("<i", index))

    def test_an_entry_without_its_text_is_an_error_after_the_others(self):
        for version in (1, 2, 3):
            for index in (3, -1):
                path = self.write("astray.locres", self.index_of_greeting(locres(version), index))
                for texts, kept in (((), self.EXPECTED.replace("Olá", "")), (("old",), "\tdoor_title\tOld Door\n"),
                                    # Its text could have this one.
                                    (("olá",), "")):
                    with self.subTest(version=version, index=index, texts=texts):
                        code, out, err = run("ue-locres", path, *texts)
                        self.assertEqual((code, out), (1, kept))
                        self.assertIn("ue-locres: greeting points past the text table\n", err)

    def test_a_long_key_is_cut_in_its_message(self):
        for size, shown in ((256, "k" * 256), (257, "k" * 256 + "...")):
            with self.subTest(size=size):
                body = struct.pack("<I", 1) + fstring("") + struct.pack("<I", 1) + fstring("k" * size) + struct.pack("<Ii", 0, 5)
                head = LOCRES_MAGIC + b"\x01"
                data = head + struct.pack("<q", len(head) + 8 + len(body)) + body + struct.pack("<I", 0)
                code, _, err = run("ue-locres", self.write("key.locres", data))
                self.assertEqual((code, err), (1, f"ue-locres: {shown} points past the text table\n"))

    def references(self, data, *counts):
        """The file with these reference counts in place of the ones of its texts."""
        head, table = data[:(at := struct.unpack_from("<q", data, 17)[0])], data[at:]
        for text, count in zip(("Old Door", "Push\tthe door\nslowly", "Olá"), counts, strict=True):
            old = fstring(text) + struct.pack("<i", 1)
            self.assertEqual(table.count(old), 1)
            table = table.replace(old, fstring(text) + struct.pack("<i", count))
        return head + table

    def test_texts_that_no_entry_uses_are_reported(self):
        # Version 1 has no reference counts, and in the others the file itself says that nothing uses it.
        for data in (self.index_of_greeting(locres(1), 0),
                     self.references(self.index_of_greeting(locres(3), 0), 2, 1, 0),
                     self.references(self.index_of_greeting(locres(3), 0), 2, 1, -1)):
            path = self.write("unused.locres", data)
            code, out, err = run("ue-locres", path)
            self.assertEqual((code, out), (0, self.EXPECTED.replace("Olá", "Old Door")))
            self.assertEqual(err, f"ue-locres: {path}: 1 texts of the table are not shown, since no entry uses them\n")

    def test_a_text_with_fewer_entries_than_its_reference_count_is_an_error(self):
        message = "1 texts have fewer entries than their reference count, so some are missing or have another text\n"
        for version in (2, 3):
            path = self.write("moved.locres", self.index_of_greeting(locres(version), 0))
            for texts, kept in (((), self.EXPECTED.replace("Olá", "Old Door")), (("olá",), "")):
                with self.subTest(version=version, texts=texts):
                    code, out, err = run("ue-locres", path, *texts)
                    self.assertEqual((code, out, err), (1, kept, f"ue-locres: {path}: {message}"))

    def test_a_text_with_more_entries_than_its_reference_count_is_reported(self):
        # Two entries share a text, and a tool that doesn't count wrote 1 for it.
        for counts in ((1, 1, 0), (-1, -1, 0)):
            path = self.write("shared.locres", self.references(self.index_of_greeting(locres(3), 0), *counts))
            code, out, err = run("ue-locres", path)
            self.assertEqual((code, out), (0, self.EXPECTED.replace("Olá", "Old Door")))
            self.assertIn(f"{1 if counts[0] == 1 else 2} texts have more entries than their reference count\n", err)

    def test_entries_that_a_damaged_count_leaves_out_are_an_error(self):
        for version in (1, 2, 3):
            good = locres(version)
            namespaces = 25 if version == 1 else 29
            for texts in ((), ("olá",)):
                with self.subTest(version=version, texts=texts):
                    path = self.write("count.locres", good[:namespaces] + bytes(4) + good[namespaces + 4:])
                    code, out, err = run("ue-locres", path, *texts)
                    self.assertEqual((code, out), (1, ""), err)
                    self.assertIn("those bytes before the text table look like entries that a damaged count left out\n", err)
        # The number of entries is the only sign when the ones left out share their texts with others and nothing counted
        # the references.
        shared = self.references(self.index_of_greeting(locres(3), 0), 1, 1, 0)
        table = struct.unpack_from("<q", shared, 17)[0]
        shared = shared[:table] + struct.pack("<I", 2) + shared[table + 4:-len(fstring("Olá") + bytes(4))]
        self.assertEqual(run("ue-locres", self.write("shared.locres", shared))[0], 0)
        path = self.write("shared.locres", shared[:29] + struct.pack("<I", 1) + shared[33:])
        code, out, err = run("ue-locres", path)
        self.assertEqual((code, out.count("\n")), (1, 2), err)
        self.assertIn("the file declares 3 entries and has 2\n", err)
        self.assertIn("a damaged count left out\n", err)
        # Here the reference count is the only sign.
        counted = self.references(self.index_of_greeting(locres(3), 0), 2, 1, 0)
        counted = counted[:table] + struct.pack("<I", 2) + counted[table + 4:-len(fstring("Olá") + bytes(4))]
        self.assertEqual(run("ue-locres", self.write("counted.locres", counted))[0], 0)
        path = self.write("counted.locres", counted[:25] + struct.pack("<II", 2, 1) + counted[33:])
        code, out, err = run("ue-locres", path)
        self.assertEqual((code, out.count("\n")), (1, 2), err)
        self.assertNotIn("the file declares", err)
        self.assertIn("a damaged count left out\n", err)

    def test_entries_left_out_of_version_1_are_an_error_when_others_have_their_text(self):
        good = self.index_of_greeting(locres(1), 0)
        table = struct.unpack_from("<q", good, 17)[0]
        shared = good[:table] + struct.pack("<I", 2) + good[table + 4:-len(fstring("Olá"))]
        self.assertEqual(run("ue-locres", self.write("shared.locres", shared))[0], 0)
        code, out, err = run("ue-locres", self.write("shared.locres", shared[:25] + struct.pack("<I", 1) + shared[29:]))
        self.assertEqual((code, out.count("\n")), (1, 2), err)
        self.assertIn("a damaged count left out\n", err)

    def test_zeros_before_the_text_table_are_not_entries(self):
        for version in (1, 2, 3):
            with self.subTest(version=version):
                good = locres(version)
                table = struct.unpack_from("<q", good, 17)[0]
                unused = fstring("Unused") + (bytes(4) if version >= 2 else b"")
                texts = struct.unpack_from("<I", good, table)[0]
                data = (good[:17] + struct.pack("<q", table + 15) + good[25:table] + bytes(15)
                        + struct.pack("<I", texts + 1) + good[table + 4:] + unused)
                code, out, err = run("ue-locres", self.write("zeros.locres", data))
                self.assertEqual((code, out), (0, self.EXPECTED), err)
                self.assertIn("1 texts of the table are not shown", err)

    def test_bytes_before_the_text_table_are_reported(self):
        # The reference counts of version 2 say that no entry is missing, however many bytes there are.
        for version, extra in ((1, b"extra"), (2, b"more than an entry"), (3, b"more than an entry")):
            with self.subTest(version=version):
                good = locres(version)
                table = struct.unpack_from("<q", good, 17)[0]
                bad = good[:17] + struct.pack("<q", table + len(extra)) + good[25:table] + extra + good[table:]
                code, out, err = run("ue-locres", self.write("gap.locres", bad))
                self.assertEqual((code, out), (0, self.EXPECTED))
                self.assertIn(f"{len(extra)} bytes between the entries and the text table are ignored", err)

    def test_strings_that_unreal_does_not_write_are_reported(self):
        def wide(text):
            raw = text.encode("utf-16-le", "surrogatepass") + b"\0\0"
            return struct.pack("<i", -(len(raw) // 2)) + raw

        for string, shown, found in ((struct.pack("<i", 4) + b"Ol\xe1\0", "Olá", 1), (wide("Ol\ud83d"), "Ol\\xd83d", 1),
                                     (wide("\udc00\ud83dx"), "\\xdc00\\xd83dx", 1), (wide("Ol\U0001f600"), "Ol\U0001f600", 0)):
            for version in (0, 3):
                with self.subTest(shown=shown, version=version):
                    data = locres(version).replace(fstring("Olá"), string)
                    code, out, err = run("ue-locres", self.write("odd.locres", data))
                    self.assertEqual((code, out), (0, self.EXPECTED.replace("Olá", shown)))
                    self.assertEqual(err.count("1 strings are neither ASCII nor valid UTF-16"), found, err)

    def test_truncated(self):
        code, _, err = run("ue-locres", self.write("t.locres", locres(0)[:-5]))
        self.assertEqual(code, 1)
        self.assertIn("not a readable locres", err)

    def test_string_table_offset_outside_the_file(self):
        good = locres(2)
        for offset in (-2, -40, len(good)):
            with self.subTest(offset=offset):
                bad = good[:17] + struct.pack("<q", offset) + good[25:]
                code, _, err = run("ue-locres", self.write("off.locres", bad))
                self.assertEqual(code, 1)
                self.assertIn(f"string table offset {offset} is outside the file", err)

    def test_text_table_overlapping_the_entries(self):
        good = locres(3)
        bad = good[:17] + struct.pack("<q", 25) + good[25:]
        code, _, err = run("ue-locres", self.write("overlap.locres", bad))
        self.assertEqual(code, 1)
        self.assertIn("string table offset 25 overlaps the entries", err)

    def test_text_without_its_terminator(self):
        good = locres(3)
        # The last text of the table, "Olá" in UTF-16, loses its terminator to its reference count.
        at = good.rfind(fstring("Olá"))
        bad = good[:at] + struct.pack("<i", -3) + "Olá".encode("utf-16-le") + struct.pack("<i", 1)
        code, _, err = run("ue-locres", self.write("noterm.locres", bad))
        self.assertEqual(code, 1)
        self.assertIn("has no terminator", err)

    def test_entry_count_that_does_not_match_is_reported(self):
        good = locres(3)
        bad = good[:25] + struct.pack("<I", 9) + good[29:]
        code, out, err = run("ue-locres", self.write("count.locres", bad))
        self.assertEqual(code, 0, err)
        self.assertEqual(out, self.EXPECTED)
        self.assertIn("declares 9 entries and has 3", err)


class SaveTest(Files):
    OLD = Gvas(package=500, custom_versions=False, inner_array_tag=False)
    NEW = Gvas(package=522, custom_versions=True, inner_array_tag=True)

    def test_version_says_which_one_runs(self):
        self.assertRegex(self.ok("ue-save", "--version"), r"\Aue-save (\(Python\)|[0-9.]+ \(Rust\))\n\Z")

    def test_header_and_values(self):
        out = self.ok("ue-save", "props", self.write("old.sav", self.OLD.build()))
        self.assertIn("save version 1, package version 500, engine 4.27.2-0 ++UE4+Release-4.27, "
                      "0 custom versions, class /Script/Game.MySave_C\n", out)
        for line in ("SaveSlot\tStrProperty\t10 bytes\t'slot1'", "Score\tIntProperty\t4 bytes\t42",
                     "Hard\tBoolProperty\t0 bytes\ttrue", "SavedAt\tStructProperty DateTime\t8 bytes\t2026-10-24T21:37:26",
                     "Where\tStructProperty Vector\t12 bytes\t(1.5, -2.0, 3.0)",
                     "Maps\tArrayProperty NameProperty\t22 bytes\t2 items ['Town', 'Lake']"):
            self.assertIn(line, out)
        # The save ends with the flag that says the object has no GUID.
        self.assertNotIn("object GUID", out)
        self.assertNotIn("bytes after", out)

    def test_object_guid_after_the_property_list(self):
        body = self.OLD.head() + self.OLD.props()[:-4]
        guid = bytes(range(16))
        # An FGuid is four little-endian 32-bit words, each printed as 8 hex digits (Guid.cpp).
        cases = [(struct.pack("<I", 1) + guid, "object GUID 03020100070605040B0A09080F0E0D0C\n"),
                 (struct.pack("<I", 0) + b"actors", f"6 bytes after the object GUID flag, from offset {len(body) + 4}"),
                 (struct.pack("<I", 1) + guid + b"xy", f"2 bytes after the object GUID, from offset {len(body) + 20}"),
                 # A flag is 0 or 1, and one without its 16 bytes isn't the flag either.
                 (struct.pack("<I", 7), f"4 bytes after the property list, from offset {len(body)}"),
                 (struct.pack("<I", 1) + guid[:8], f"12 bytes after the property list, from offset {len(body)}")]
        for i, (tail, line) in enumerate(cases):
            with self.subTest(tail=tail):
                self.assertIn(line, self.ok("ue-save", "props", self.write(f"guid{i}.sav", body + tail)))

    def test_custom_versions_and_guid_bytes(self):
        out = self.ok("ue-save", "props", self.write("new.sav", self.NEW.build()))
        self.assertIn("package version 522, engine 4.27.2-0 ++UE4+Release-4.27, 2 custom versions", out)
        self.assertIn("Score\tIntProperty\t4 bytes\t42", out)

    def test_struct_fields_and_struct_arrays_with_and_without_inner_tag(self):
        for save in (self.OLD, self.NEW):
            with self.subTest(package=save.package):
                out = self.ok("ue-save", "props", self.write(f"d{save.package}.sav", save.build()), "--depth", "1")
                self.assertIn("  [0]\n    Key\tNameProperty\t10 bytes\t'Doors'\n    Count\tIntProperty\t4 bytes\t3\n"
                              "  [1]\n    Key\tNameProperty\t9 bytes\t'Keys'\n", out)
                self.assertIn("Player\tStructProperty PlayerData", out)
                self.assertIn("  Health\tFloatProperty\t4 bytes\t0.5", out)
                self.assertNotIn("unreadable", out)

    def test_bytes_left_in_a_struct_are_counted(self):
        # One item is missing from the count of the array, and the struct has bytes after its None.
        for save in (self.OLD, self.NEW):
            good = save.build()
            array = good.replace(struct.pack("<i", 2) + fstring("Key" if save is self.OLD else "Records"),
                                 struct.pack("<i", 1) + fstring("Key" if save is self.OLD else "Records"), 1)
            tail = fstring("None") + b"abc"
            struct_ = save.head() + save.struct_tag("Player", "PlayerData", tail) + fstring("None") + struct.pack("<i", 0)
            with self.subTest(package=save.package):
                out = self.ok("ue-save", "props", self.write("items.sav", array), "--depth", "1")
                self.assertRegex(out, r"\n  \([0-9]+ bytes after the fields aren't read\)\n")
                out = self.ok("ue-save", "props", self.write("struct.sav", struct_), "--depth", "1")
                self.assertIn("\n  (3 bytes after the fields aren't read)\n", out)
                self.assertNotIn("aren't read", self.ok("ue-save", "props", self.write("good.sav", good), "--depth", "2"))

    def test_an_empty_soft_path_has_no_bytes_to_report(self):
        for name, body in (("one name", fstring("None") + bytes(4)), ("two names", fstring("None") * 2 + bytes(4))):
            data = (self.NEW.head() + self.NEW.struct_tag("Icon", "SoftObjectPath", body) + fstring("None")
                    + struct.pack("<i", 0))
            with self.subTest(name):
                self.assertNotIn("aren't read", self.ok("ue-save", "props", self.write("soft.sav", data), "--depth", "1"))
        # The same bytes in another struct are fields that weren't read.
        data = (self.NEW.head() + self.NEW.struct_tag("Icon", "PlayerData", fstring("None") + bytes(4))
                + fstring("None") + struct.pack("<i", 0))
        self.assertIn("(4 bytes after the fields aren't read)",
                      self.ok("ue-save", "props", self.write("other.sav", data), "--depth", "1"))

    def test_a_compressed_save_cut_in_a_chunk_header_is_an_error(self):
        whole = chunked(self.OLD.build())
        tag = struct.pack("<Q", 0x9E2A83C1)
        for name, tail in (("tag.sav", tag[:5]), ("header.sav", tag + bytes(10))):
            with self.subTest(name):
                self.assertIn("is cut short", self.malformed(name, whole + tail))
        code, _, err = run("ue-save", "props", self.write("tail.sav", whole + b"tail"))
        self.assertEqual(code, 0, err)
        self.assertIn("4 bytes after the last compressed chunk aren't read", err)

    def test_an_oodle_library_in_the_current_folder_has_to_be_asked_for(self):
        import _ctypes

        data = bytearray(chunked(self.OLD.build(), block=1 << 20))
        data[data.find(b"\x78", 4 + 48)] = 0x8C
        save = self.write("oodle.sav", bytes(data))
        # A library that isn't Oodle.
        with open(_ctypes.__file__, "rb") as source:
            self.write("other.bin", source.read())
        path = os.path.join(os.curdir, "other.bin")
        for given, message in (("other.bin", f"runs its code. If you trust it, write {path}"), (path, f"{path} isn't an Oodle library")):
            with self.subTest(given):
                result = subprocess.run([sys.executable, python_tool("ue-save"), "props", save, "--oodle", given],
                                        cwd=self.tmp.name, capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn(message, result.stderr)

    def test_structs_nested_past_the_recursion_limit_are_an_error(self):
        body = fstring("None")
        for _ in range(2000):
            body = self.OLD.struct_tag("S", "Data", body) + fstring("None")
        data = self.OLD.head() + body + struct.pack("<i", 0)
        code, _, err = run("ue-save", "props", self.write("deep.sav", data), "--depth", "100000")
        self.assertEqual(code, 1, err)
        self.assertNotIn("Traceback", err)
        self.assertIn("nested too deep", err)

    def test_compressed_save(self):
        data = self.OLD.build()
        path = self.write("c.sav", chunked(data))
        out = os.path.join(self.tmp.name, "c.gvas")
        self.ok("ue-save", "unpack", path, out)
        with open(out, "rb") as fh:
            self.assertEqual(fh.read(), data)
        self.assertIn("Score\tIntProperty\t4 bytes\t42", self.ok("ue-save", "props", path))

    def test_a_signal_while_writing_over_a_file_leaves_the_whole_one(self):
        # A lease holds the program in its opening of the file, which only Linux offers.
        if sys.platform != "linux":
            return
        import fcntl
        data = self.OLD.build()
        path = self.write("s.sav", chunked(data))
        target = os.path.join(self.tmp.name, "s.gvas")
        # A broken lease is told with SIGIO, which would end the tests.
        self.addCleanup(signal.signal, signal.SIGIO, signal.signal(signal.SIGIO, lambda *_: None))
        for number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            with self.subTest(signal.Signals(number).name):
                with open(target, "wb") as output:
                    output.write(b"old")
                with open(target, "rb") as held:
                    fcntl.fcntl(held, fcntl.F_SETLEASE, fcntl.F_WRLCK)
                    process = subprocess.Popen([sys.executable, python_tool("ue-save"), "unpack", path, target],
                                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    self.addCleanup(process.kill)
                    deadline = time.monotonic() + 30
                    while fcntl.fcntl(held, fcntl.F_GETLEASE) == fcntl.F_WRLCK:
                        self.assertIsNone(process.poll())
                        self.assertLess(time.monotonic(), deadline, "the program didn't open the file")
                        time.sleep(0.01)
                    process.send_signal(number)
                    fcntl.fcntl(held, fcntl.F_SETLEASE, fcntl.F_UNLCK)
                    status = process.wait(30)
                with open(target, "rb") as written:
                    self.assertEqual(written.read(), data)
                # The signal still ends the program, as the interruption that it is.
                self.assertIn(status, (130, -number))

    def test_a_signal_ends_the_opening_of_a_pipe_that_nothing_reads(self):
        # What the program waits on is read from /proc, which only Linux has.
        if sys.platform != "linux":
            return
        path = self.write("p.sav", chunked(self.OLD.build()))
        pipe = os.path.join(self.tmp.name, "p.gvas")
        os.mkfifo(pipe)
        process = subprocess.Popen([sys.executable, python_tool("ue-save"), "unpack", path, pipe],
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.addCleanup(process.wait)
        self.addCleanup(process.kill)
        deadline = time.monotonic() + 30
        waits = []
        # The kernel names the function that a blocked opening of a pipe waits in, and any thread can be the one opening.
        while not any("partner" in name or "fifo" in name for name in waits):
            self.assertIsNone(process.poll())
            self.assertLess(time.monotonic(), deadline, "the program didn't open the pipe")
            time.sleep(0.01)
            waits = []
            for task in glob.glob(f"/proc/{process.pid}/task/*"):
                with open(f"{task}/wchan") as state:
                    waits.append(state.read())
        process.send_signal(signal.SIGTERM)
        # A signal held here would never be raised, since the opening never ends.
        self.assertEqual(process.wait(30), -signal.SIGTERM)

    def test_oodle_blocks_need_the_library(self):
        data = bytearray(chunked(self.OLD.build(), block=1 << 20))
        start = data.find(b"\x78", 4 + 48)
        data[start] = 0x8C
        code, _, err = run("ue-save", "props", self.write("o.sav", bytes(data)))
        self.assertEqual(code, 1)
        self.assertIn("pass --oodle", err)

    def malformed(self, name, data):
        code, out, err = run("ue-save", "props", self.write(name, data))
        self.assertEqual(code, 1, out)
        return err

    def test_type_names_are_escaped(self):
        data = self.OLD.build().replace(fstring("IntProperty"), fstring("Int\x1b[2JProperty"), 1)
        out = self.ok("ue-save", "props", self.write("esc.sav", data))
        self.assertNotIn("\x1b", out)
        self.assertIn("Int\\x1b[2JProperty", out)

    def test_date_out_of_range(self):
        for ticks in (-1, 1 << 62):
            with self.subTest(ticks=ticks):
                data = self.OLD.build().replace(struct.pack("<q", TICKS), struct.pack("<q", ticks), 1)
                out = self.ok("ue-save", "props", self.write("date.sav", data))
                self.assertIn(f"SavedAt\tStructProperty DateTime\t8 bytes\t{ticks} ticks, not a valid date", out)

    def test_truncated_header(self):
        self.assertIn("runs past byte 12", self.malformed("short.sav", self.OLD.build()[:12]))

    def test_negative_size_stops(self):
        data = self.OLD.build()
        i = data.find(fstring("IntProperty")) + len(fstring("IntProperty"))
        bad = data[:i] + struct.pack("<i", -64) + data[i + 4:]
        self.assertIn("declares -64 bytes", self.malformed("neg.sav", bad))

    def test_array_count_larger_than_its_bytes(self):
        data = self.OLD.build()
        i = data.find(fstring("Records") + fstring("ArrayProperty"))
        count_at = data.find(struct.pack("<i", 2) + fstring("Key"), i)
        bad = data[:count_at] + struct.pack("<i", 0x7FFFFFFF) + data[count_at + 4:]
        out = self.unreadable("count.sav", bad, 1, "--depth", "1")
        self.assertIn("\n  (unreadable: the array declares 2147483647 items but its bytes end after 2)\n", out)
        self.assertIn("Player\tStructProperty PlayerData", out)

    def test_a_list_that_breaks_after_one_of_its_fields_is_unreadable(self):
        save = self.OLD
        score = save.tag("Score", "IntProperty", struct.pack("<i", 42))
        after = save.tag("Last", "IntProperty", struct.pack("<i", 2)) + fstring("None") + struct.pack("<i", 0)
        # The list of each struct breaks after Score, or in the tag of its first field.
        too_long = save.tag("Extra", "IntProperty", b"", size=99)
        items = struct.pack("<i", 2) + score + fstring("None") + score
        for name, broken in (
                ("no end", save.struct_tag("S", "Data", score)),
                ("size", save.struct_tag("S", "Data", too_long + fstring("None"))),
                ("item", save.tag("S", "ArrayProperty", items, fstring("StructProperty")))):
            with self.subTest(name):
                out = self.unreadable(f"{name}.sav", save.head() + broken + after, 1, "--depth", "1")
                self.assertIn("(unreadable: ", out)
                self.assertNotIn("not a tagged property list", out)
                self.assertIn("\nLast\tIntProperty\t4 bytes\t2\n", out)
        # At --depth 0 the fields aren't listed, so nothing of the listing is missing.
        self.ok("ue-save", "props", self.write("shallow.sav", save.head() + save.struct_tag("S", "Data", score) + after))

    def test_a_struct_that_is_not_a_list_is_not_a_failure(self):
        # A GameplayTagContainer is a count and names, and a soft object path from UE 5.1 is two names and a string.
        # Both are written without tags.
        for name, body in (("GameplayTagContainer", struct.pack("<i", 1) + fstring("Ability.Jump")),
                           ("SoftObjectPath", fstring("/Game/Maps/A") + fstring("A") + fstring("")),
                           ("SoftObjectPath", fstring("/Game/BP_DoorProperty") + fstring("BP_DoorProperty") + fstring(""))):
            with self.subTest(name, size=len(body)):
                data = self.OLD.head() + self.OLD.struct_tag("S", name, body) + fstring("None") + struct.pack("<i", 0)
                code, out, err = run("ue-save", "props", self.write("own.sav", data), "--depth", "1")
                self.assertEqual((code, err), (0, ""), out)
                self.assertIn("  (not a tagged property list: ", out)

    def test_bytes_after_a_value_are_counted(self):
        texts = struct.pack("<i", 1) + fstring("a") + b"xyz"
        data = (self.OLD.head() + self.OLD.tag("Long", "IntProperty", struct.pack("<i", 1) + b"\x09\x09")
                + self.OLD.tag("Texts", "ArrayProperty", texts, fstring("NameProperty")) + fstring("None")
                + struct.pack("<i", 0))
        code, out, err = run("ue-save", "props", self.write("left.sav", data))
        self.assertEqual((code, err), (0, ""))
        self.assertIn("Long\tIntProperty\t6 bytes\t1\n  (2 bytes after the value aren't read)\n"
                      "Texts\tArrayProperty NameProperty\t13 bytes\t1 items ['a']\n  (3 bytes after the value aren't read)\n",
                      out)

    def test_zlib_block_larger_than_declared(self):
        data = bytearray(chunked(b"GVAS" + b"\0" * 60))
        sizes = 4 + 32
        c, u = struct.unpack_from("<QQ", data, sizes)
        struct.pack_into("<Q", data, sizes + 8, u - 1)
        struct.pack_into("<Q", data, 4 + 24, u - 1)
        self.assertIn("doesn't hold the 63 bytes", self.malformed("bomb.sav", bytes(data)))

    def test_block_size_out_of_range(self):
        data = bytearray(chunked(self.OLD.build()))
        struct.pack_into("<Q", data, 4 + 8, 1 << 40)
        self.assertIn("block size 1099511627776", self.malformed("block.sav", bytes(data)))

    def test_newer_property_tags_are_refused(self):
        # Version 3 adds a UE5 package version before the engine version.
        ue5 = self.NEW.head(ue5=1012, engine=(5, 4, 0)) + self.NEW.props()
        code, out, err = run("ue-save", "props", self.write("ue5.sav", ue5))
        self.assertEqual(code, 1)
        self.assertIn("package version 522/1012", out)
        self.assertIn("UE 5.4 and newer", err)

    def blocks(self, data, block=1 << 20):
        """chunked() with one block, and where its compressed size and its data start."""
        c = bytearray(chunked(data, block=block))
        return c, 4 + 32, 4 + 48

    def test_zlib_block_has_to_be_one_complete_stream(self):
        c, sizes, start = self.blocks(self.OLD.build())
        clen = struct.unpack_from("<Q", c, sizes)[0]
        for name, cut in (("checksum", -4), ("extra", 3)):
            with self.subTest(name):
                bad = c[:start + clen + min(cut, 0)] + b"XYZ"[:max(cut, 0)]
                struct.pack_into("<Q", bad, sizes, clen + cut)
                struct.pack_into("<Q", bad, 4 + 16, clen + cut)
                self.assertIn("isn't one complete stream", self.malformed(f"{name}.sav", bytes(bad)))

    def test_block_table_has_to_add_up_to_the_totals(self):
        c, _, _ = self.blocks(self.OLD.build())
        struct.pack_into("<Q", c, 4 + 16, 999)
        self.assertIn("doesn't add up to its totals", self.malformed("totals.sav", bytes(c)))

    def test_total_expansion_is_capped(self):
        c, _, _ = self.blocks(self.OLD.build())
        struct.pack_into("<Q", c, 4 + 24, (1 << 30) + 1)
        self.assertIn("past the limit of 1073741824 in all", self.malformed("total.sav", bytes(c)))

    def test_zlib_with_a_smaller_window(self):
        data = self.OLD.build()
        z = zlib.compressobj(wbits=9)
        packed = z.compress(data) + z.flush()
        self.assertEqual(packed[0], 0x18)
        save = b"SAVE" + struct.pack("<QQQQ", 0x9E2A83C1, 1 << 20, len(packed), len(data))
        save += struct.pack("<QQ", len(packed), len(data)) + packed
        self.assertIn("Score\tIntProperty\t4 bytes\t42", self.ok("ue-save", "props", self.write("w9.sav", save)))

    def test_block_size_written_as_the_tag_is_the_legacy_size(self):
        c, _, _ = self.blocks(self.OLD.build())
        struct.pack_into("<Q", c, 4 + 8, 0x9E2A83C1)
        self.assertIn("Score\tIntProperty\t4 bytes\t42", self.ok("ue-save", "props", self.write("tag.sav", bytes(c))))

    def test_arrays_of_native_structs_are_read_as_values(self):
        save = self.NEW
        cases = (("Guid", b"".join(bytes([i]) * 16 for i in range(3)), ["[0]\t" + "00" * 16, "[2]\t" + "02" * 16]),
                 ("Vector", struct.pack("<6f", 1, 2, 3, 4, 5, 6), ["[0]\t(1.0, 2.0, 3.0)", "[1]\t(4.0, 5.0, 6.0)"]),
                 # FColor keeps its bytes as B, G, R, A, here a LightColor of FF9C3F.
                 ("Color", bytes([63, 156, 255, 255, 0, 0, 0, 128, 1, 2, 3, 4]),
                  ["[0]\t(R=255,G=156,B=63,A=255)", "[2]\t(R=3,G=2,B=1,A=4)"]))
        for struct_name, items, lines in cases:
            with self.subTest(struct_name):
                count = len(lines) if struct_name == "Vector" else 3
                array = struct.pack("<i", count) + save.struct_tag("Ids", struct_name, b"", size=len(items)) + items
                data = save.head() + save.tag("Ids", "ArrayProperty", array, fstring("StructProperty")) + fstring("None")
                out = self.ok("ue-save", "props", self.write(f"{struct_name}.sav", data), "--depth", "1")
                for line in lines:
                    self.assertIn(line, out)
                self.assertNotIn("not a tagged property list", out)

    def test_property_list_without_none_stops(self):
        data = self.OLD.build()
        cut = data[:data.find(fstring("Hard"))]
        err = self.malformed("cut.sav", cut)
        self.assertIn("without None", err)

    def test_negative_array_count_is_unreadable(self):
        save = self.OLD
        data = (save.head() + save.tag("Maps", "ArrayProperty", struct.pack("<i", -1), fstring("NameProperty"))
                + save.tag("Score", "IntProperty", struct.pack("<i", 42)) + fstring("None"))
        out = self.unreadable("negcount.sav", data, 1)
        self.assertIn("Maps\tArrayProperty NameProperty\t4 bytes\t(unreadable: array count -1)\nScore\tIntProperty\t4 bytes\t42\n",
                      out)

    def unreadable(self, name, data, count, *args):
        """The listing of a save that has `count` things that can't be read, which is all of it and a status of 1."""
        code, out, err = run("ue-save", "props", self.write(name, data), *args)
        self.assertEqual(code, 1, err)
        self.assertIn(f"{name}: the listing is incomplete, with {count} of its values unreadable\n", err)
        return out

    def test_texts_with_utf16_that_is_not_valid_are_counted(self):
        def wide(text):
            raw = text.encode("utf-16-le", "surrogatepass") + b"\0\0"
            return struct.pack("<i", -(len(raw) // 2)) + raw

        save = self.OLD
        texts = struct.pack("<i", 3) + wide("\udbff") + wide("\U0001f600") + wide("\ufffd")
        # The name of the array is read twice, to tell whether its items have a tag of their own.
        half = wide("Key\udc00")
        items = struct.pack("<i", 1) + half + fstring("IntProperty") + struct.pack("<iii", 4, 0, 7) + fstring("None")
        data = (save.head() + save.tag("Name", "StrProperty", wide("a\ud83d b \ud800"))
                + save.tag("Maps", "ArrayProperty", texts, fstring("NameProperty"))
                + save.tag("S", "ArrayProperty", items, fstring("StructProperty")) + fstring("None"))
        path = self.write("half.sav", data)
        code, out, err = run("ue-save", "props", path, "--depth", "1")
        self.assertEqual((code, err), (0, f"ue-save: {path}: 3 texts have UTF-16 that isn't valid, shown as U+FFFD\n"))
        self.assertIn("\t'a\ufffd b \ufffd'\n", out)
        self.assertIn("\t3 items ['\ufffd', '\U0001f600', '\ufffd']\n", out)
        self.assertIn("    Key\ufffd\tIntProperty\t4 bytes\t7\n", out)
        # It is said also when the listing fails after it.
        code, _, err = run("ue-save", "props", self.write("cut.sav", data[:-6]))
        self.assertEqual(code, 1)
        self.assertIn(": 2 texts have UTF-16 that isn't valid", err)

    def test_fixed_array_elements_show_their_index(self):
        save = self.OLD
        data = (save.head() + save.tag("Score", "IntProperty", struct.pack("<i", 10), index=1)
                + save.tag("Score", "IntProperty", struct.pack("<i", 30), index=3) + fstring("None"))
        out = self.ok("ue-save", "props", self.write("index.sav", data))
        self.assertIn("Score[1]\tIntProperty\t4 bytes\t10\nScore[3]\tIntProperty\t4 bytes\t30", out)

    def test_header_follows_the_save_version(self):
        name = "/Script/" + "A" * 505
        v1 = self.OLD.head(class_name=name) + fstring("None")
        self.assertIn(f"0 custom versions, class {name}", self.ok("ue-save", "props", self.write("v1.sav", v1)))
        # A game declared version 2 and left the block out, so a class name there means no block.
        v2 = self.OLD.head(save_version=2) + fstring("None")
        self.assertIn("no custom version block, class /Script/Game.MySave_C",
                      self.ok("ue-save", "props", self.write("v2.sav", v2)))


FIXTURES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures", "ue")


def fixtures(kind):
    """The entries of fixtures/ue/manifest.json of one kind, by file."""
    with open(os.path.join(FIXTURES, "manifest.json"), encoding="utf-8") as source:
        return {entry["file"]: entry for entry in json.load(source)["files"] if entry["kind"] == kind}


def archive_entries(data):
    """(namespace, key, translation) of each entry of a .archive, the JSON file in UTF-16 that the
    localization pipeline of Unreal keeps next to the .locres it compiles."""
    def walk(node, namespace):
        for child in node.get("Children", []):
            yield namespace, child["Key"], child["Translation"]["Text"]
        for sub in node.get("Subnamespaces", []):
            yield from walk(sub, sub["Namespace"])
    return list(walk(json.loads(data.decode("utf-16")), ""))


def locres_line(*fields):
    """An entry as ue-locres prints it, with tabs, line breaks, backslashes and unprintable
    characters escaped."""
    special = {"\t": "\\t", "\n": "\\n", "\r": "\\r", "\\": "\\\\"}
    return "\t".join("".join(special.get(c, c if c.isprintable() else f"\\x{ord(c):02x}") for c in field)
                     for field in fields)


class FixtureFiles(Files):
    def fixture(self, entry):
        """The bytes of a fixture, checked against the SHA-256 of the manifest."""
        with open(os.path.join(FIXTURES, entry["file"]), "rb") as source:
            data = source.read()
        self.assertEqual(hashlib.sha256(data).hexdigest(), entry["sha256"], entry["file"])
        return data


class FixtureManifest(FixtureFiles):
    def test_every_file_matches_the_manifest(self):
        """The copies keep the bytes of the commits they come from, so no checkout may change them,
        and the folder holds only what the manifest lists besides its own files."""
        with open(os.path.join(FIXTURES, "manifest.json"), encoding="utf-8") as source:
            files = json.load(source)["files"]
        for entry in files:
            with self.subTest(file=entry["file"]):
                self.fixture(entry)
        here = {os.path.relpath(os.path.join(folder, name), FIXTURES).replace(os.sep, "/")
                for folder, _, names in os.walk(FIXTURES) for name in names}
        self.assertEqual(here - {"README.md", "manifest.json", "fetch_fixtures.py"}, {entry["file"] for entry in files})


class EngineLocres(FixtureFiles):
    """The .locres files of the LocalizationTutorial project at the commits where it used UE 4.27
    and 5.1, compared with the .archive files of the same commits."""

    def test_every_entry_matches_the_archive(self):
        archives = fixtures("archive")
        namespaces, texts = set(), []
        for name, entry in fixtures("locres").items():
            with self.subTest(file=name):
                self.fixture(entry)
                entries = archive_entries(self.fixture(archives[entry["archive"]]))
                # The compiled file leaves out the entries that have no translation.
                expected = sorted(locres_line(*e) for e in entries if e[2])
                code, out, err = run("ue-locres", os.path.join(FIXTURES, name))
                self.assertEqual((code, err), (0, ""))
                self.assertEqual(sorted(out.splitlines()), expected)
                namespaces.update(e[0] for e in entries)
                texts += [e[2] for e in entries]
        self.assertEqual({entry["engine"] for entry in fixtures("locres").values()}, {"4.27", "5.1"})
        # Unreal writes an empty namespace and texts that aren't ASCII in their own ways.
        self.assertIn("", namespaces)
        self.assertTrue(any(not text.isascii() for text in texts))


class GvasSaves(FixtureFiles):
    """Saves from the tests of the gvas crate. The values expected here are the ones that the tests
    of gvas and gvas2json expect, in the format of ue-save."""

    def props(self, name):
        entry = fixtures("save")["saves/" + name]
        self.fixture(entry)
        return self.ok("ue-save", "props", os.path.join(FIXTURES, entry["file"]), "--depth", "2")

    def test_slot1(self):
        # tests/common/slot1.rs of gvas.
        ticks = 637864237380020000
        when = (datetime.datetime(1, 1, 1) + datetime.timedelta(microseconds=ticks // 10)).isoformat()
        f_property = struct.unpack("<f", struct.pack("<f", 3.14159))[0]
        expected = [
            "save version 2, package version 522, engine 4.27.2-18319896 ++UE4+Release-4.27, 57 custom versions, "
            "class /Script/UE4SaveFile.TestSaveGame",
            "u8_test\tByteProperty None\t1 bytes\t129",
            "i8_test\tInt8Property\t1 bytes\t-123",
            "ushort_test\tUInt16Property\t2 bytes\t65530",
            "short_test\tInt16Property\t2 bytes\t-32764",
            "uint32_test\tUInt32Property\t4 bytes\t4294967294",
            "int32_test\tIntProperty\t4 bytes\t-2147483647",
            "ulong_test\tUInt64Property\t8 bytes\t18446744073709551614",
            "long_test\tInt64Property\t8 bytes\t-9223372036854775807",
            f"f_property\tFloatProperty\t4 bytes\t{f_property}",
            "d_property\tDoubleProperty\t8 bytes\t3.14159265358979",
            "str_property\tStrProperty\t16 bytes\t'Hello world'",
            "struct_property\tStructProperty CustomStruct\t60 bytes",
            "  test_field\tUInt64Property\t8 bytes\t12345",
            f"date_time_property\tStructProperty DateTime\t8 bytes\t{when}",
            "array_of_structs\tArrayProperty StructProperty\t206 bytes\t2 items",
            "  [0]",
            "    test_field\tUInt64Property\t8 bytes\t10",
            "  [1]",
            "    test_field\tUInt64Property\t8 bytes\t10",
            "array_of_ints\tArrayProperty IntProperty\t24 bytes\t5 items",
            "array_of_strings\tArrayProperty StrProperty\t85 bytes\t3 items " + repr(["Hello world from array"] * 3)]
        self.assertEqual(self.props("Slot1.sav").splitlines(), expected)

    def test_regression_01(self):
        # resources/test/sample1.json of gvas2json, which holds the same file as sample1.sav, writes
        # the Guid with dashes in the order of its bytes. Unreal prints each of its four
        # little-endian words as 8 hex digits (EGuidFormats::Digits in Guid.cpp).
        raw = bytes.fromhex("D49982B3-DF3D-D549-B4AE-57C71D5838E4".replace("-", ""))
        guid = "".join(f"{word:08X}" for word in struct.unpack("<4I", raw))
        self.assertEqual(guid, "B38299D449D53DDFC757AEB4E438581D")
        expected = ["save version 2, package version 517, engine 4.23.1-9631420 ++UE4+Release-4.23, 45 custom versions, "
                    "class /Script/SaveTest.TestSaveGame",
                    f"Thing\tStructProperty Guid\t16 bytes\t{guid}"]
        self.assertEqual(self.props("regression_01.bin").splitlines(), expected)


if __name__ == "__main__":
    unittest.main()
