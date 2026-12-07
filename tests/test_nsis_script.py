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
import json
import lzma
import os
import struct
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
import zlib

TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "nsis-script")
MAGIC = b"\xef\xbe\xad\xdeNullsoftInst"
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
    top = 4 + 8 * 8
    blocks = [(top, 0), (top, 0), (top, len(entries)), (top + len(packed), 0), (top + len(packed) + len(raw_table), 0), (0, 0), (0, 0), (0, 0)]
    return struct.pack("<I", 0) + b"".join(struct.pack("<II", *block) for block in blocks) + packed + raw_table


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
    top = 104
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
    common = struct.pack("<I", 0) + b"".join(struct.pack("<II", *block) for block in blocks)
    common += bytes(100 - len(common)) + struct.pack("<I", size)
    return common + packed + raw_table + languages


def lzma_data(data, dictionary=1 << 20):
    props = bytes([0x5D]) + struct.pack("<I", dictionary)
    return props + lzma.compress(data, format=lzma.FORMAT_RAW, filters=[
        {"id": lzma.FILTER_LZMA1, "lc": 3, "lp": 0, "pb": 2, "dict_size": dictionary}])


def deflate_data(data):
    compressor = zlib.compressobj(9, zlib.DEFLATED, -15)
    return compressor.compress(data) + compressor.flush()


def installer(block, layout):
    size = len(block)
    if layout == "stored":
        body = struct.pack("<I", size) + block
    elif layout == "solid":
        body = lzma_data(struct.pack("<I", size) + block)
    elif layout == "solid-looks-flagged":
        # Dictionary of 8 MiB, the default, whose props read as 0x8000005d.
        body = lzma_data(struct.pack("<I", size) + block, 1 << 23)
    elif layout == "lzma":
        packed = lzma_data(block)
        body = struct.pack("<I", 0x80000000 | len(packed)) + packed
    else:
        packed = deflate_data(block)
        body = struct.pack("<I", 0x80000000 | len(packed)) + packed
    return framed(body, size)


def framed(body, size, stub=b"MZ" + bytes(510)):
    """The first header and the data that follows it, after a stub of a multiple of 512 bytes."""
    first = struct.pack("<I", 2) + MAGIC + struct.pack("<II", size, len(body) + 28)
    return stub + first + body


def signed(value):
    """A 32-bit parameter such as a root key, as the signed field of an entry."""
    return value - (1 << 32) if value >= 1 << 31 else value


# The start of an NSIS bzip2 block, 0x31, an origin pointer of 3 bytes and the map of byte ranges.
BZIP2_START = b"\x31\x00\x06\x1e\xff\xff"


REG_SZ = 1
ACTIONS = [(CREATE_DIR, TEMP), (EXTRACT, 0, "keygen.exe"), (EXEC, TEMP + "\\keygen.exe"), (DELETE, TEMP + "\\keygen.exe"),
           (WRITE_REG, -0x7FFFFFFF, "Software\\Run", "Start", "evil.exe", REG_SZ, REG_SZ), (SLEEP, 5), (RET,)]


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
    def test_each_way_of_storing_the_header(self):
        block = header(ACTIONS)
        for layout in ("stored", "solid", "solid-looks-flagged", "lzma", "deflate"):
            with self.subTest(layout=layout):
                code, out, err = self.run_tool(installer(block, layout))
                self.assertEqual(code, 0, err)
                self.assertIn("Exec\t$TEMP\\keygen.exe", out)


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

    def test_flow_control_isnt_printed_as_an_action(self):
        out = self.result()
        self.assertNotIn("Sleep", out[:out.index("[Instructions]")])

    def test_unknown_opcode_is_counted_by_number(self):
        self.assertIn("1\top99", self.result([(99, 0)]))

    def test_variables_are_spelled_out(self):
        cases = (("\x03耕", "$INSTDIR"), ("\x03肀", "$0"), ("\x03肁", "$1"), ("\x03肊", "$R0"), ("\x03肙", "$TEMP"))
        for stored, expected in cases:
            with self.subTest(expected=expected):
                self.assertIn(f"DeleteFile\t{expected}\\a.txt", self.result([(DELETE, stored + "\\a.txt")]))

    def test_numbers_past_127_use_the_second_run_of_bits(self):
        # 200 is 72 in the low 7 bits and 1 in the next 7, each with its high bit set.
        self.assertIn("DeleteFile\t$var200\\a.txt", self.result([(DELETE, "\x03臈\\a.txt")]))

    def test_shell_folders_and_language_strings_stay_visible(self):
        out = self.result([(DELETE, "\x02₁\\a.txt"), (DELETE, "\x01肂")])
        self.assertIn("$SHELL(0x2081)\\a.txt", out)
        self.assertIn("$LANG(2)", out)

    def test_a_parameter_that_is_a_language_string_shows_its_text(self):
        # makensis stores $(name) as -index - 1, and each language table holds the text of index 0.
        cases = [([(1033, ["a.exe"]), (1046, ["a.exe"])], "a.exe"),
                 ([(1033, ["a.exe"]), (1046, ["b.exe"])], "[1033] a.exe | [1046] b.exe"),
                 ([(1033, ["a.exe"]), (1046, [-5])], "[1033] a.exe | [1046] $LANG(0)"),
                 # An offset past the string table is no text either.
                 ([(1033, ["a.exe"]), (1046, [99999])], "[1033] a.exe | [1046] $LANG(0)")]
        for tables, expected in cases:
            with self.subTest(expected=expected):
                block = language_header([(EXEC, -1), (EXEC, -1)], tables)
                code, out, err = self.run_tool(installer(block, "solid"))
                self.assertEqual(code, 0, err)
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
        block = language_header([(EXEC, -1), (EXEC, -2)], tables)
        code, out, err = self.run_tool(installer(block, "solid"))
        self.assertEqual(code, 0, err)
        lines = out.split("\n")
        self.assertEqual(lines[0], "Exec\tx$LANG(0)")
        self.assertTrue(lines[1].endswith("[language strings cut at 8192 characters]"), lines[1][-60:])
        self.assertLess(len(lines[1]), 8300)
        # Strings that expand to nothing at every level are bounded by the count of expansions.
        tables = [(1033, [lang(k + 1) * 4 for k in range(15)] + [""])]
        code, out, err = self.run_tool(installer(language_header([(EXEC, -1)], tables), "solid"))
        self.assertEqual(code, 0, err)
        self.assertEqual(out.split("\n")[0], "Exec\t[language strings cut at 8192 characters]")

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
        code, out, err = self.run_tool(installer(header(entries), "solid"))
        self.assertEqual(code, 2)
        self.assertIn("the output is incomplete", err)
        self.assertIn("[output stopped before instruction 83 of 100", out)
        self.assertEqual(sum(line.startswith("DeleteFile\t") for line in out.split("\n")), 83)
        self.assertIn("100\tDeleteFile", out[out.index("[Instructions]"):])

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

    def test_a_deflate_stream_that_starts_like_bzip2_is_read(self):
        # A stored deflate block whose first byte also has the padding bits set reads as 0x31.
        plain = struct.pack("<I", len(header(ACTIONS))) + header(ACTIONS)
        body = b"\x31" + struct.pack("<HH", len(plain), len(plain) ^ 0xFFFF) + plain
        code, out, err = self.run_tool(framed(body, len(header(ACTIONS))))
        self.assertEqual(code, 0, err)
        self.assertIn("Exec\t$TEMP\\keygen.exe", out)

    def test_control_characters_are_escaped(self):
        out = self.result([(DELETE, "red\x1b[31m.txt")])
        self.assertNotIn("\x1b", out)
        self.assertIn("\\u001b[31m", out)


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

    def test_output_never_passes_its_limit(self):
        self.tool.MAX_OUTPUT = 3000
        for length in (10, 200, 900, 2900, 5000):
            for uses in (1, 3, 40):
                with self.subTest(length=length, uses=uses):
                    entries = [(DELETE, "x" * length)] + [(DELETE, 1)] * (uses - 1) + [(99 + k,) for k in range(uses)]
                    code, out = self.main(installer(header(entries), "solid"), "--strings")
                    self.assertLessEqual(len(out), self.tool.MAX_OUTPUT)
                    if code:
                        self.assertIn("stopped", out)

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
        rest = bytes(range(200))
        for name, body in (("compressed header", struct.pack("<I", 0x80000000 | 206) + BZIP2_START + rest),
                           ("solid", BZIP2_START + rest)):
            with self.subTest(layout=name):
                code, _, err = self.run_tool(framed(body, 4000))
                self.assertEqual(code, 2)
                self.assertIn("compressed with bzip2", err)

    def test_data_that_only_starts_with_0x31_is_not_called_bzip2(self):
        # The origin pointer can't pass the largest block, and the map of byte ranges can't be empty.
        for name, start in (("origin too far", b"\x31\x0e\x00\x00\xff\xff"), ("empty map", b"\x31\x00\x06\x1e\x00\x00"),
                            ("too short", b"\x31\x00\x06")):
            with self.subTest(case=name):
                code, _, err = self.run_tool(framed(start + bytes(range(50)) if name != "too short" else start, 4000))
                self.assertEqual(code, 2)
                self.assertNotIn("bzip2", err)

    def test_absurd_header_size_is_refused(self):
        data = bytearray(installer(header(ACTIONS), "stored"))
        position = data.index(MAGIC) + len(MAGIC)
        struct.pack_into("<I", data, position, 1 << 31)
        code, out, err = self.run_tool(bytes(data))
        self.assertEqual(code, 2)
        self.assertIn("makes no sense", err)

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
        return data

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
        decoy, real = self.unpack(fixtures["3.13-stored"]), self.unpack(fixtures["3.13-lzma"])
        stub = b"MZ" + bytes(438) + decoy
        stub += bytes(-len(stub) % 512)
        code, out, err = self.run_tool(stub + real)
        self.assertEqual(code, 0, err)
        self.assertEqual(out, self.run_tool(real)[1])
        code, _, err = self.run_tool(b"MZ" + bytes(438) + decoy)
        self.assertEqual(code, 2)
        # The trimmed copy keeps the zeros of the stub before its header.
        self.assertIn(f"the only NSIS header, at {440 + decoy.find(MAGIC) - 4:#x}, isn't at a multiple of 512", err)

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

