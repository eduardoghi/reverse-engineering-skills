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
import random
import struct
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
import zlib

TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "nsis-script")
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


def program(*sections):
    """A program with these sections. Each one has a name, what Windows loads of it and, if any, the rest of it in the file."""
    # The time in the headers reads as imul eax, eax, 65535, which isn't code.
    data = struct.pack("<2s58xI4sHHI8x3H", b"MZ", 64, b"PE\0\0", 0x14C, len(sections), 0xFFFFC069, 2, 0, 0x10B)
    start, contents = len(data) + 40 * len(sections), b""
    for name, loaded, *rest in sections:
        content = b"".join([loaded, *rest])
        data += struct.pack("<8s4I16x", name, len(loaded), 4096, len(content), start + len(contents))
        contents += content
    data += contents
    return data + bytes(-len(data) % 512)


def multiplies_by(number):
    """The code of an installer, imul eax, eax, number."""
    return program((b".text", b"\x69\xc0" + struct.pack("<I", number)))


def signed(value):
    """A 32-bit parameter such as a root key, as the signed field of an entry."""
    return value - (1 << 32) if value >= 1 << 31 else value


# The start of an NSIS bzip2 block, 0x31, an origin pointer of 3 bytes and the map of byte ranges.
BZIP2_START = b"\x31\x00\x06\x1e\xff\xff"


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
        text = "settings logging to %d".encode("utf-16-le")
        # Only what Windows loads of the sections with the code tells such an installer.
        cases = [(program((b".data", text)), {"LogText": 1, "LockWindow": 2, "op70": 1, "Return": 1})]
        cases += [(stub, {"SectionSet": 1, "FileWriteUTF16": 2, "op71": 1, "Return": 1})
                  for stub in (program((b".rsrc", text)), program((b".data", b"", text)), program() + text.ljust(512, b"\0"))]
        for stub, expected in cases:
            with self.subTest(expected=expected):
                code, out, err = self.run_tool(framed(struct.pack("<I", len(block)) + block, len(block), stub))
                self.assertEqual((code, err), (0, ""))
                counts = (line.split("\t") for line in out.split("[Instructions]\n")[1].splitlines())
                self.assertEqual({name: int(count) for count, name in counts}, expected)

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
        self.assertEqual(code, 0, err)
        lines = out.split("\n")
        self.assertEqual(lines[0], "Exec\tx$LANG(0)")
        self.assertTrue(lines[1].endswith("[language strings cut at 8192 characters]"), lines[1][-60:])
        self.assertLess(len(lines[1]), 8300)
        # Strings that expand to nothing at every level are bounded by the count of expansions.
        tables = [(1033, [lang(k + 1) * 4 for k in range(15)] + [""])]
        code, out, err = self.run_tool(installer(language_header([(EXEC, -1), (RET,)], tables), "solid"))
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
        block = header(ACTIONS + [(DELETE, "a" * 64), (RET,)])
        plain = struct.pack("<I", len(block)) + block
        body = b"\x31" + struct.pack("<HH", len(plain), len(plain) ^ 0xFFFF) + plain
        code, out, err = self.run_tool(framed(body, len(block)))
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
                code, _, err = self.run_tool(framed(body, len(block), multiplies_by(multiplier)))
                self.assertEqual(code, expected, err)
                self.assertNotIn("is packed", err)
        # Without that number in the code the script still prints, and the status says that it wasn't checked.
        code, out, err = self.run_tool(framed(body, len(block)))
        self.assertEqual(code, 2)
        self.assertIn("[Instructions]", out)
        self.assertIn("the code of this installer is packed", err)

    def test_a_size_in_the_data_of_the_installer_is_not_its_code(self):
        # An icon with the bytes of imul eax, eax, 4096, next to code that multiplies by 1064.
        size = 1064
        block = bytearray(header(ACTIONS))
        for index, (offset, number) in enumerate(struct.iter_unpack("<II", bytes(block[4:4 + 8 * 5]))):
            if index > 1:
                struct.pack_into("<II", block, 4 + 8 * index, offset + size, number)
        struct.pack_into("<I", block, 4 + 8 + 4, 1)
        block[COMMON_HEADER:COMMON_HEADER] = bytes(size)
        code_part, icon = (b"\x69\xc0" + struct.pack("<I", number) for number in (size, 4096))
        stub = program((b".text", code_part), (b".rsrc", icon))
        code, _, err = self.run_tool(framed(struct.pack("<I", len(block)) + block, len(block), stub))
        self.assertEqual((code, err), (0, ""))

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

    def test_an_instruction_that_writes_outside_of_the_variables_is_refused(self):
        def is_refused(entry, logs=False):
            script = load_tool().Script(header([entry]), logs)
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
        for field, entry in ((1, (32,)), (1, (33,)), (1, (37, 0, 0, 0, 1)), (2, (41, 0, 0, 1)), (2, (58,))):
            entry = [*entry, *[0] * (7 - len(entry))]
            for value, expected in ((last, False), (last + 1, True), (-1, False)):
                entry[field] = value
                self.assertEqual(is_refused(entry), expected, entry)
        # Push, Exch, SetBrandingImage and Exec have a text, a number or a place in the stack there, and so do the functions
        # that set a field of a section or the text of an installation type.
        others = [(31, last + 1), (31, last + 1, 0, 1), (37, last + 1), (41, 0, last + 1), (63, 0, last + 1, -2),
                  (64, 0, last + 1, 1)]
        for entry in others:
            self.assertFalse(is_refused(entry), entry)
        # LogText has a text in a logging build, where SectionSet is the next one.
        self.assertFalse(is_refused((63, 0, last + 1), True))
        self.assertTrue(is_refused((64, 0, last + 1, 2), True))
        self.assertTrue(is_refused((64, 1, 1, -4), True))

    def test_language_tables_that_do_not_fit_are_refused(self):
        block = bytearray(language_header([(EXEC, -1), (RET,)], [(1033, ["a.exe"])]))
        struct.pack_into("<I", block, 100, 9)
        self.assertEqual(self.run_tool(installer(bytes(block), "stored"))[0], 2)

    def test_a_text_that_goes_on_past_the_table_is_refused(self):
        block = header([(DELETE, "a.txt"), (RET,)])
        self.assertEqual(self.run_tool(installer(block, "stored"))[0], 0)
        cut = bytearray(block[:-2])
        struct.pack_into("<I", cut, 4 + 8 * 4, len(cut))
        self.assertEqual(self.run_tool(installer(bytes(cut), "stored"))[0], 2)

    def test_a_header_that_reads_in_two_ways_is_refused(self):
        # The first bytes of this solid deflate stream, 00 ff 30 00, are also the size of a stored header. That one starts
        # five bytes before the real one, so its block table has other numbers of the real one times 256, and its
        # instruction and its text are where the real one has nothing. The stream has no compressed block and nothing after
        # it, or the installer that reads it would refuse it.
        size = 0x30FF00
        text, offsets = table(["decoy.txt"])
        real = bytearray(header([(EXEC, "real.exe"), (RET,)]).ljust(size, b"\0"))
        struct.pack_into("<I", real, 32, 3)
        struct.pack_into("<I", real, 40, 1)  # a language, without which the installer never gets to .onInit
        struct.pack_into("<i", real, 108, 0)  # .onInit
        real[163:191] = struct.pack("<7i", DELETE, offsets["decoy.txt"], *[0] * 5)
        real[507:507 + len(text)] = text
        for length in (size, size + 1):
            with self.subTest(length=length):
                plain = struct.pack("<I", length) + real + bytes(8)
                code, out, err = self.run_tool(framed(stored_deflate(plain, 0x30FF), size))
                self.assertEqual((code, out), (2, ""))
                self.assertIn("more than one way", err)

    def test_a_second_reading_counts_whatever_its_first_instruction_is(self):
        # The solid reading of the test above, longer than the first header says, starts here with a number that is no
        # opcode, which the installer skips.
        size = 0x30FF00
        text, offsets = table(["decoy.txt"])
        real = bytearray(header([(0,), (EXEC, "real.exe"), (RET,)]).ljust(size, b"\0"))
        struct.pack_into("<I", real, 32, 4)
        struct.pack_into("<I", real, 40, 1)
        struct.pack_into("<i", real, 108, 0)  # .onInit
        real[163:191] = struct.pack("<7i", DELETE, offsets["decoy.txt"], *[0] * 5)
        real[763:763 + len(text)] = text
        plain = struct.pack("<I", size + 1) + real + bytes(8)
        code, out, err = self.run_tool(framed(stored_deflate(plain, 0x30FF), size))
        self.assertEqual((code, out), (2, ""))
        self.assertIn("more than one way", err)

    def test_a_reading_that_only_the_installer_accepts_counts(self):
        # A solid deflate stream of stored blocks that, from its fifth byte on, is also the stream of a compressed header. The
        # size of the header is the length of the first block of that one and half of its check, which is wrong. The installer
        # doesn't look at it, and zlib refuses it. Both headers are the same up to the texts, where the blocks that follow
        # move the text of the second one 40 bytes back.
        start = COMMON_HEADER + 2 * 28 + 2
        size, text = 0x10000 + start, start + 40
        shown = bytearray(size)
        shown[:COMMON_HEADER] = common_header([(COMMON_HEADER, 0), (COMMON_HEADER, 0), (COMMON_HEADER, 2), (start - 2, 0),
                                               (size - 14, 1), (size, 0), (0, 0), (0, 0)])
        struct.pack_into("<I", shown, 100, 14)  # the size of a language table
        struct.pack_into("<i", shown, 108, 0)  # .onInit
        struct.pack_into("<7i", shown, COMMON_HEADER, EXEC, (text - start) // 2 + 1, *[0] * 5)
        struct.pack_into("<i", shown, COMMON_HEADER + 28, RET)
        shown[start:text] = struct.pack("<BHH", 0, 0, 0) * 7 + struct.pack("<BHH", 0, 64, 0)
        for at, name in ((text, "decoy.exe"), (text + 40, "real.exe")):
            shown[at:at + 2 * len(name)] = name.encode("utf-16-le")
        struct.pack_into("<BHH", shown, text + 64, 1, size - start - 64, 0)
        body = stored_deflate(struct.pack("<I", size) + shown + bytes(1 << 16), 0x077F)
        code, out, err = self.run_tool(framed(body, size))
        self.assertEqual((code, out), (2, ""))
        self.assertIn("more than one way", err)

    def test_the_decoders_of_the_installer_agree_with_the_libraries(self):
        tool = load_tool()
        data = random.Random(1).randbytes(300) + b"some text that repeats, " * 200 + bytes(1000)
        for level, strategy in ((1, zlib.Z_DEFAULT_STRATEGY), (9, zlib.Z_DEFAULT_STRATEGY), (9, zlib.Z_FIXED), (9, zlib.Z_HUFFMAN_ONLY)):
            with self.subTest(level=level, strategy=strategy):
                stream = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strategy)
                self.assertEqual(tool.inflate_start(stream.compress(data) + stream.flush(), len(data)), data)
        for lc, lp, pb in ((3, 0, 2), (0, 4, 4), (4, 0, 0), (1, 2, 3), (2, 2, 2)):
            with self.subTest(lc=lc, lp=lp, pb=pb):
                filters = [{"id": lzma.FILTER_LZMA1, "lc": lc, "lp": lp, "pb": pb, "dict_size": 1 << 16}]
                stream = bytes([(pb * 5 + lp) * 9 + lc]) + struct.pack("<I", 1 << 16)
                stream += lzma.compress(data, format=lzma.FORMAT_RAW, filters=filters)
                self.assertEqual(tool.lzma_start(stream, len(data)), data)

    def test_the_decoders_of_the_installer_take_what_the_libraries_refuse(self):
        # What the decoders of the exehead of NSIS 3.13 give for each of these.
        tool = load_tool()
        letters = bytes(range(64, 104))
        eight_literal_bits = bytes.fromhex("0800001000552010c70d00d40dc74074dd41e91ff94ef117b59d08dc5de832fec38d88b5be8316af63ed05f2cd")
        self.assertEqual(tool.lzma_start(eight_literal_bits, 32), letters[:32])
        self.assertIsNone(tool.lzma_start(eight_literal_bits, 1000))
        # The stream copies 40 bytes from 40 back, with a dictionary of 32.
        wrapped = bytes.fromhex("5d20000000002010445259f26834777bcda38922b46344d5f063518b2a837a4d6136b206da96693d143d04b9f288580d4399875e98"
                                "b5bbada3bcdae15edc79937c7d98aeeb2daffffe071800")
        self.assertEqual(tool.lzma_start(wrapped, 64), letters + letters[32:] * 3)
        # Five bits of position, one more than the table has room for, so the odds of some decisions are shared.
        shared = bytes.fromhex("e10010000000201053ec1df58fe5099aad868da918edf080b74490967ec355ff900000")
        self.assertEqual(tool.lzma_start(shared, 62), letters[:20] + letters[:12] + bytes(30))
        # A stored block with a wrong check, then one of fixed codes with a length of 3 at a distance of 4 and its end.
        far = b"\0\x01\0\0\0A" + int(("1" "10" "0000001" "00011" "0000000")[::-1], 2).to_bytes(3, "little")
        self.assertEqual(tool.inflate_start(far, 4), b"A\0\0\0")
        for data in (b"", b"\7", b"\0\1\0\0\0"):
            self.assertIsNone(tool.inflate_start(data, 4))

    def test_odds_from_the_memory_after_the_table_count_as_a_reading(self):
        # The installer reads 5000 bytes from this stream when the allocator puts the dictionary 20 bytes after the table, and
        # nothing when there are zeros there.
        tool = load_tool()
        stream = bytes.fromhex("24401f0000000060f6d33d66b5b1533b00e04434568391170087bb43ecdde4d954c55fc2667d8a95ff054c3457adf6d73f8df8f2"
                               "0a12e000")
        self.assertTrue(tool.only_installer_reads(tool.lzma_start, stream, 5000, False))

    def test_a_length_from_the_memory_before_the_dictionary_is_refused(self):
        # The stream copies 2 bytes from 2 back, with a dictionary of 1, so half of the length of the header is what the
        # allocator keeps before the dictionary.
        tool = load_tool()
        with self.assertRaisesRegex(tool.NsisError, "more than one way"):
            tool.only_installer_reads(tool.lzma_start, bytes.fromhex("5d01000000000080247ac8a66161c27744c71c3746263250"), 70000, True)

    def test_a_header_that_is_not_whole_is_refused(self):
        # The bytes that miss are past every block, so only the size tells.
        block = header([(DELETE, "a.txt"), (RET,)]) + bytes(8)
        for missing in (0, 1, 4):
            cut = block[:len(block) - missing]
            packed = lzma_data(cut)
            bodies = {"solid": lzma_data(struct.pack("<I", len(block)) + cut),
                      "lzma": struct.pack("<I", 0x80000000 | len(packed)) + packed}
            for layout, body in bodies.items():
                with self.subTest(missing=missing, layout=layout):
                    self.assertEqual(self.run_tool(framed(body, len(block)))[0], 2 if missing else 0)

    def test_a_dictionary_smaller_than_the_header_is_refused(self):
        # The installer wraps a distance longer than the dictionary, so it reads something else than liblzma does.
        block = header([(DELETE, "a.txt"), (DELETE, "b" * 4000), (RET,)])
        for dictionary, expected in ((4096, 2), (1 << 20, 0)):
            with self.subTest(dictionary=dictionary):
                body = lzma_data(struct.pack("<I", len(block)) + block, dictionary)
                self.assertEqual(self.run_tool(framed(body, len(block)))[0], expected)

    def test_a_table_of_literals_that_the_installer_makes_too_small_is_refused(self):
        block = header([(DELETE, "a.txt"), (RET,)])
        for lp, pb, expected in ((2, 1, 2), (1, 0, 2), (1, 1, 0), (0, 2, 0)):
            with self.subTest(lp=lp, pb=pb):
                filters = [{"id": lzma.FILTER_LZMA1, "lc": 1, "lp": lp, "pb": pb, "dict_size": 1 << 16}]
                packed = bytes([(pb * 5 + lp) * 9 + 1]) + struct.pack("<I", 1 << 16)
                packed += lzma.compress(block, format=lzma.FORMAT_RAW, filters=filters)
                code, out, _ = self.run_tool(framed(struct.pack("<I", 0x80000000 | len(packed)) + packed, len(block)))
                self.assertEqual((code, bool(out)), (expected, not expected))

    def test_a_header_at_the_start_of_the_file_is_not_the_installer(self):
        block = header([(DELETE, "a.txt"), (RET,)])
        code, _, err = self.run_tool(framed(struct.pack("<I", len(block)) + block, len(block), b""))
        self.assertEqual(code, 2)
        self.assertIn("no NSIS header", err)

    def test_an_ansi_installer_with_the_texts_of_a_unicode_one_is_refused(self):
        block = header([(DELETE, "a.txt"), (RET,)])
        for size, expected in ((24 + 1024, 2), (24 + 8192, 2), (24 + 2048, 0), (24 + 16384, 0)):
            with self.subTest(size=size):
                code, out, err = self.run_tool(framed(struct.pack("<I", len(block)) + block, len(block), multiplies_by(size)))
                self.assertEqual(code, expected, err)
                self.assertEqual("ANSI" in err, bool(expected))

    def test_a_bzip2_table_of_any_length_is_recognized(self):
        # One byte in use, two tables and one selector, then code lengths that go up and down before they settle.
        start = "0" * 24 + "1" + "0" * 15 + "1" + "0" * 15 + "010" + "0" * 14 + "1" + "0" + "01010"
        tool = load_tool()
        for turns in (0, 100, 60000):
            with self.subTest(turns=turns):
                bits = f"{0x31:08b}" + start + "1011" * turns + "0" * 400
                bits += "0" * (-len(bits) % 8)
                self.assertTrue(tool.bzip2_block(int(bits, 2).to_bytes(len(bits) // 8, "big")))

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
        return multiplies_by(2072) + data[512:]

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
        stub = program((b".text", b"\x69\xc0" + struct.pack("<I", 2072)), (b".rsrc", decoy))
        code, out, err = self.run_tool(stub + real)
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

