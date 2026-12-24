"""Check HSP bytecode against compiler fixtures and malformed CS records."""

import hashlib
import json
import os
import struct
from pathlib import Path

from test_hsp_unpack import FIXTURES, ToolCase, script

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py

DISASM = FIXTURES / "disasm"
REVIEW = FIXTURES / "disasm-review"


def with_code(ax, *words, label=None):
    """Replace CS with the given words and leave the other sections at their original offsets. label is the word of CS
    that the first label leads to."""
    data = bytearray(ax)
    offset, size = struct.unpack_from("<II", data, 16)
    code = struct.pack(f"<{len(words)}H", *words)
    if len(code) > size:
        raise ValueError("replacement CS exceeds the fixture allocation")
    data[offset:offset + len(code)] = code
    struct.pack_into("<I", data, 20, len(code))
    if label is not None:
        labels, = struct.unpack_from("<I", data, 32)
        struct.pack_into("<I", data, labels, label)
    return data


class DisasmTests(ToolCase):
    def disasm(self, *args, marks=""):
        status, out, err = self.run_tool("disasm", *args)
        if marks:
            self.assertEqual(status, 2)
            self.assertTrue(err.endswith(f"the listing is incomplete, with {marks}, marked in it\n"), err)
        else:
            self.assertEqual((status, err), (0, ""))
        return out.splitlines()

    def test_fixture_hashes(self):
        manifest = json.loads((DISASM / "manifest.json").read_text(encoding="utf-8"))
        for name, info in (manifest["inputs"] | manifest["fixtures"]).items():
            with self.subTest(name=name):
                path = FIXTURES / name if name == "pack.hsp" else DISASM / name
                data = path.read_bytes()
                self.assertEqual(len(data), info["size"])
                self.assertEqual(hashlib.sha256(data).hexdigest(), info["sha256"])

    def test_official_bytecode_types_flags_and_operands(self):
        for version in ("3.51", "3.6", "3.7"):
            with self.subTest(version=version):
                lines = self.disasm(DISASM / f"{version}-flow.ax", "--hsp-version", version)
                # Use the raw token columns as well as the resolved operands.
                rows = [line.split(maxsplit=5) for line in lines[2:]]
                self.assertFalse(any("invalid" in row[-1] or "unknown" in row[-1] for row in rows))
                self.assertIn(["00000060", "5004", "0003", "INUM", "single|argument", "3"], rows)
                self.assertIn(["000000c0", "8004", "00011170", "INUM", "wide", "70000"], rows)
                self.assertIn(["000000d6", "8004", "fffffffe", "INUM", "wide", "-2"], rows)
                self.assertIn(["000000e8", "0003", "003e", "DNUM", "-", "DS+0x3e 2.5"], rows)
                self.assertIn(["000000a8", "0002", "003a", "STRING", "-", "DS+0x3a 'abc'"], rows)
                by_address = {row[0]: row[-1] for row in rows}
                self.assertEqual(by_address["0000004c"], "onexit")
                self.assertEqual(by_address["000000a0"], "strlen")
                self.assertEqual(by_address["00000100"], "if skip 13 words -> CS+0x00000120")
                self.assertEqual(by_address["0000011a"], "else skip 4 words -> CS+0x00000128")
                self.assertEqual(by_address["00000004"], "OT[0] -> CS+0x00000018")
                self.assertEqual(by_address["00000128"], "repeat")
                self.assertEqual(by_address["0000012c"], "OT[7] -> CS+0x00000174")
                self.assertEqual(by_address["00000146"], "continue")
                self.assertEqual(by_address["00000160"], "break")
                self.assertEqual(by_address["00000168"], "gosub")
                self.assertEqual(by_address["0000016c"], "OT[6] -> CS+0x00000048")
                self.assertEqual(by_address["00000170"], "loop")
                self.assertEqual(by_address["0000017c"], "foreach-check")
                self.assertEqual(by_address["00000084"], "FINFO[0] module function 'triple' -> OT[1] -> CS+0x00000008")
                self.assertEqual(by_address["000001a8"], "MINFO[1] structure FINFO[1] 'counterbox'")
                self.assertEqual(by_address["000001b0"], "FINFO[3] module command 'boxadd' -> OT[4] -> CS+0x00000030")
                self.assertEqual(by_address["000001d0"], "FINFO[4] DLL 'kernel32.dll' export 'GetTickCount'")
                self.assertIn("goto (dynamic target)", by_address.values())
                self.assertIn("exgoto", by_address.values())

    def test_version_selection_uses_explicit_table_for_conflicts(self):
        old = self.disasm(DISASM / "3.51-flow.ax")
        self.assertIn("using 3.51 mnemonics", old[0])
        for compiled, expected in (("3.6", "resume"), ("3.7", "varprop")):
            with self.subTest(version=compiled):
                path = DISASM / f"{compiled}-flow.ax"
                auto = self.disasm(path)
                self.assertIn("using 3.6 and 3.7 mnemonics", auto[0])
                ambiguous = next(line for line in auto if line.startswith("000001dc"))
                self.assertTrue(ambiguous.endswith("ambiguous opcode 0x1e (3.6 resume / 3.7 varprop)"))
                selected = self.disasm(path, "--hsp-version", compiled)
                self.assertTrue(next(line for line in selected if line.startswith("000001dc")).endswith(expected))
        self.assertTrue(any("ambiguous opcode 0x1f (3.6 yield / 3.7 unknown)" in line
                            for line in self.disasm(DISASM / "3.6-flow.ax")))

    def test_unknown_header_requires_explicit_mnemonic_selection(self):
        data = bytearray(with_code(script(), 0x200f, 0x10))
        struct.pack_into("<I", data, 4, 0x370)
        path = self.write(data)
        code, out, err = self.run_tool("disasm", path)
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("unknown AX version 0x370", err)
        self.assertTrue(self.disasm(path, "--hsp-version", "3.7")[-1].endswith("end"))

    def test_dpmx_and_standalone_ax_disassemble_identically(self):
        version = ("--hsp-version", "3.6")
        self.assertEqual(self.disasm(DISASM / "3.6-flow.dpm", *version), self.disasm(DISASM / "3.6-flow.ax", *version))

    def test_com_declarations_and_calls_are_resolved_by_record(self):
        lines = self.disasm(FIXTURES / "3.7-release.ax")
        output = "\n".join(lines)
        self.assertIn("FINFO[1] COM interface IID {44434241-4645-4847-494A-4B4C4D4E4F50}", output)
        self.assertIn("FINFO[2] COM vtable slot 2 IID {44434241-4645-4847-494A-4B4C4D4E4F50}", output)
        self.assertIn("ProgID 'Scripting.Dictionary'", output)
        self.assertIn("FINFO[4] COM vtable slot 6 IID {00020400-0000-0000-C000-000000000046}", output)
        self.assertIn("CLSID '{0002DF01-0000-0000-C000-000000000046}'", output)
        self.assertNotIn("fixture_invoke", output)

    def test_typed_ds_references_keep_numeric_bytes_out_of_strings(self):
        lines = self.disasm(FIXTURES / "metadata" / "3.7" / "review-ds.ax")
        output = "\n".join(lines)
        self.assertIn("DS+0x35 1.5839800103804824e+40", output)
        self.assertIn("DS+0x3d 'normal string'", output)
        self.assertNotIn("ABCDEFGHnormal string", output)

    def test_encoding_uses_typed_strings(self):
        # An invalid byte for both encodings that sits directly before the valid UTF-8 string.
        path = FIXTURES / "encoding" / "3.6-utf8-unmarked.ax"
        data = bytearray(path.read_bytes())
        code_start, = struct.unpack_from("<I", data, 16)
        ds, size = struct.unpack_from("<II", data, 24)
        data[ds:ds] = b"\x81"
        struct.pack_into("<I", data, 12, len(data))
        struct.pack_into("<I", data, 28, size + 1)
        for field in (32, 40, 48, 56, 64, 72, 80, 104):
            offset, = struct.unpack_from("<I", data, field)
            struct.pack_into("<I", data, field, offset + 1)
        # The AX is mes at offset 0, and the string operand at offset 4 changes from DS+0 to DS+1.
        self.assertEqual(struct.unpack_from("<H", data, code_start + 4)[0] & 0x0fff, 2)
        struct.pack_into("<H", data, code_start + 6, 1)
        output = "\n".join(self.disasm(self.write(data)))
        self.assertIn("DS+0x1 '日本語のサンプル'", output)

    def test_unknown_records_preserve_alignment(self):
        data = with_code(script(), 0x2ffe, 0x1234, 0x200b, 0x55, 0, 0x200f, 0x10)
        rows = self.disasm(self.write(data), marks="2 unknown opcodes")[2:]
        self.assertIn("TYPE_ffe", rows[0])
        self.assertTrue(rows[0].endswith("unknown opcode 0x1234"))
        self.assertTrue(rows[1].endswith("unknown opcode 0x55 skip 0 words -> CS+0x0000000a"))
        self.assertTrue(rows[2].startswith("0000000a"))
        self.assertTrue(rows[2].endswith("end"))

    def test_invalid_references_and_non_token_targets_are_explicit(self):
        data = with_code(script(extra=bytes(32)), 0x200b, 0, 1, 0x1004, 1,
                         0x2009, 0x0f, 0x0002, 0xffff, 0x2009, 0x0f, 0x0003, 0xffff,
                         0x200f, 0, 0x0007, 0, 0x2001, 0x7000, 0x0000, 0x77)
        marks = "1 instruction with operand problems, 1 unknown opcode and 5 invalid references"
        rows = self.disasm(self.write(data), marks=marks)[2:]
        self.assertTrue(rows[0].endswith("invalid CS target 0x8"))
        self.assertTrue(rows[3].endswith("DS+0xffff (invalid string reference)"))
        self.assertTrue(rows[5].endswith("DS+0xffff (invalid double reference)"))
        self.assertTrue(rows[7].endswith("OT[0] (invalid label index)"))
        self.assertIn("var[28672] (invalid variable index) [problem: ", rows[8])
        self.assertTrue(rows[9].endswith("unknown mark 0x77"))

    def test_opcodes_of_plugins_name_the_plugin(self):
        # The runtime loads the second one only on demand, so it has no opcodes, and nothing registers a third type.
        ax = script(strings=["text " * 9], plugins=[(0, "first.dll", "init"), (-1, "second.dll", "init")])
        code, out, err = self.run_tool("disasm", self.write(with_code(ax, 0x2012, 5, 0x0012, 6)))
        self.assertEqual(code, 0, err)
        self.assertEqual([row.split(maxsplit=5)[-1] for row in out.splitlines()[2:]],
                         ["plug-in 'first.dll' opcode 0x5", "plug-in 'first.dll' opcode 0x6"])
        self.assertIn("2 opcodes of plug-ins in the listing. Only the DLL of each plug-in tells", err)
        self.assertEqual(err.count("\n"), 1)
        rows = self.disasm(self.write(with_code(ax, 0x2013, 5, 0x2014, 6)), marks="2 unknown opcodes")
        self.assertTrue(rows[2].endswith("unknown opcode 0x5"))

    def test_truncated_tokens_fail_without_printing_a_partial_listing(self):
        for words, message in (
            ((0x200f, 0x10, 0x8004, 1), "incomplete CS token operand at byte offset 0x4"),
            ((0x200f, 0x10, 0x0004), "incomplete CS token operand at byte offset 0x4"),
            ((0x200f, 0x10, 0x200b, 0), "incomplete CS conditional displacement at byte offset 0x4"),
        ):
            with self.subTest(words=words):
                code, out, err = self.run_tool("disasm", self.write(with_code(script(), *words)))
                self.assertEqual(code, 2)
                self.assertEqual(out, "")
                self.assertIn(message, err)


class ReviewRegressions(ToolCase):
    def test_official_review_fixture_hashes(self):
        manifest = json.loads((REVIEW / "manifest.json").read_text(encoding="utf-8"))
        for name, info in (manifest["inputs"] | manifest["fixtures"]).items():
            with self.subTest(name=name):
                data = (REVIEW / name).read_bytes()
                self.assertEqual(len(data), info["size"])
                self.assertEqual(hashlib.sha256(data).hexdigest(), info["sha256"])
        generated = (REVIEW / "mixed.hsp").read_text(encoding="utf-8").encode("cp932")
        self.assertEqual(hashlib.sha256(generated).hexdigest(), manifest["generated_cp932_input"]["sha256"])

    def test_dpmx_commands_select_the_runtime_startup_entry(self):
        archive = REVIEW / "start.dpm"
        code, out, err = self.run_tool("list", archive)
        self.assertEqual(code, 0, err)
        self.assertEqual([line.split("\t")[1] for line in out.splitlines()], ["extra.ax", "start.ax"])
        for command in ("script", "disasm"):
            with self.subTest(command=command):
                code, out, err = self.run_tool(command, archive)
                self.assertEqual(code, 0, err)
                self.assertIn("Startup script", out)
                self.assertNotIn("Extra script", out)
                code, out, err = self.run_tool(command, REVIEW / "extra.dpm")
                self.assertEqual(code, 2)
                self.assertEqual(out, "")
                self.assertIn("no compiled script named start.ax", err)

    def test_stored_dpmx_name_must_match_the_runtime_lookup(self):
        archive = self.write((REVIEW / "start.dpm").read_bytes().replace(b"start.ax\0", b"START.AX\0", 1))
        code, out, err = self.run_tool("script", archive)
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("no compiled script named start.ax", err)

    def test_mixed_metadata_and_literals_from_official_compilers(self):
        for version in ("3.51", "3.6", "3.7"):
            for metadata in ("cp932", "utf8"):
                with self.subTest(version=version, metadata=metadata):
                    fixture = REVIEW / f"{version}-mixed-{metadata}.ax"
                    code, out, err = self.run_tool("disasm", fixture)
                    self.assertEqual(code, 0, err)
                    self.assertEqual(err, "")
                    self.assertIn("module command '試験'", out)
                    self.assertIn("DLL '日本.dll' export '関数'", out)
                    self.assertIn("'日本語の表示'", out)
                    code, out, err = self.run_tool("script", fixture)
                    self.assertEqual(code, 0, err)
                    self.assertEqual(err, "")
                    self.assertIn("日本.dll\t関数", out.splitlines())
                    self.assertIn("[String literals]\n日本語の表示", out.replace("\r\n", "\n"))
                    self.assertEqual(out.split("[Text candidates from DS]", 1)[1].strip(), "")

    def test_explicit_encodings_control_separate_categories(self):
        fixture = REVIEW / "3.7-mixed-cp932.ax"
        code, out, err = self.run_tool("disasm", fixture, "--encoding", "cp932", "--metadata-encoding", "cp932")
        self.assertEqual(code, 0, err)
        self.assertIn("module command '試験'", out)
        self.assertNotIn("'日本語の表示'", out)
        code, out, err = self.run_tool("disasm", fixture, "--encoding", "utf-8", "--metadata-encoding", "utf-8")
        self.assertEqual(code, 0, err)
        self.assertIn("'日本語の表示'", out)
        self.assertNotIn("module command '試験'", out)

    def test_metadata_ambiguity_is_reported_and_can_be_overridden(self):
        # These names use bytes that also decode as UTF-8.
        ax = script([("ﾃｩ.dll", ["ﾃｩ"])])
        path = self.write(with_code(ax, 0x2010, 0, 0x200f, 0x10))
        code, out, err = self.run_tool("disasm", path)
        self.assertEqual(code, 0, err)
        self.assertIn("AX metadata strings fit CP932 and UTF-8", err)
        self.assertIn("--metadata-encoding", err)
        self.assertIn("DLL 'ﾃｩ.dll' export 'ﾃｩ'", out)
        code, out, err = self.run_tool("disasm", path, "--metadata-encoding", "utf-8")
        self.assertEqual(code, 0, err)
        self.assertEqual(err, "")
        self.assertIn("DLL 'é.dll' export 'é'", out)

    def test_unframed_code_segments_fail_without_a_listing(self):
        ax = (DISASM / "3.7-flow.ax").read_bytes()
        for words, message in (
            ((), "AX has an empty CS segment"),
            ((0x0004, 1), "does not start with an instruction"),
        ):
            with self.subTest(words=words):
                code, out, err = self.run_tool("disasm", self.write(with_code(ax, *words)))
                self.assertEqual(code, 2)
                self.assertEqual(out, "")
                self.assertIn(message, err)

    def assert_marked(self, data, message, *args):
        """Check that the first instruction carries the problem and the listing goes on."""
        code, out, err = self.run_tool("disasm", self.write(data), *args)
        self.assertEqual(code, 2, err)
        self.assertRegex(err, r"the listing is incomplete, with (1 instruction|\d+ instructions) with operand problems.*, marked in it\n$")
        rows = out.splitlines()[2:]
        self.assertRegex(rows[0], r"\[problem: [^]]*(" + message + r")")
        return rows

    def test_complete_tokens_can_form_incomplete_instructions(self):
        ax = (DISASM / "3.7-flow.ax").read_bytes()
        for words, message in (
            ((0x200f, 0), "incomplete CS expression"),
            ((0xa00b, 0, 0, 0, 0x200f, 0x10), "incomplete CS expression"),
            ((0x200b, 0, 0, 0x0004, 1, 0x0004, 2), "incomplete CS expression"),
            ((0x200b, 0, 0, 0x0004, 1, 0x0000, 0x0a), "missing operand"),
            ((0x2001, 0), "incomplete CS assignment"),
            ((0x2001, 0, 0x0000, 8), "incomplete CS expression"),
            ((0x200b, 0, 0, 0x000d, 2), "incomplete CS expression"),
            ((0x2009, 0x0f, 0x000d, 2, 0x0000, 40), "with an open parenthesis"),
            ((0x200f, 0x19, 0x0004, 0), "without goto or gosub"),
            ((0x200f, 0x0c, 0x0007, 0), "with missing operands"),
        ):
            with self.subTest(words=words):
                self.assert_marked(with_code(ax, *words), message)

    def test_missing_required_arguments_are_marked(self):
        end = (0x200f, 0x10)
        ax = (DISASM / "3.7-flow.ax").read_bytes()
        for words in (
            (0x200f, 0, 0x0000, ord("?"), *end),
            (0x200f, 0, 0x1004, 7, *end),
            (0x200f, 0x17, *end),
            (0x200f, 0x20, *end),
            (0x200f, 0x0d, 1, 0, *end),
            (0x200f, 0x0f, 1, 0, 0x4000, ord("?"), 0x4004, 8, *end),
            (0x2001, 0, 0, ord("("), 4, 1, 0, 0, 0, ord(")"), 0, 8, 4, 4),
            (0x200b, 0, 2, 4, 0),
            (0x2008, 0x12, *end),
            (0x2009, 0x02, *end),
        ):
            with self.subTest(words=words):
                rows = self.assert_marked(with_code(ax, *words),
                                          "incomplete CS|missing operand|invalid CS jump operand",
                                          "--hsp-version", "3.7")
                if words[-2:] == end:
                    self.assertTrue(rows[-1].endswith("end"))
                    self.assertNotIn("[problem:", rows[-1])

    def test_label_after_a_comma_is_a_target(self):
        # Published programs have `goto , *label`, which jumps as without the comma.
        ax = (DISASM / "3.7-flow.ax").read_bytes()
        for words in ((0x200f, 0, 0x4007, 0), (0x200f, 1, 0x4007, 0), (0x2008, 1, 0x4007, 0),
                      # Nothing reads what follows the label of a goto.
                      (0x200f, 0, 0x0007, 0, 0x4004, 1), (0x2008, 0, 0x000f, 1, 0x4007, 0), (0x2008, 3, 0x200f, 0, 0x0007, 0)):
            with self.subTest(words=words):
                code, out, err = self.run_tool("disasm", self.write(with_code(ax, *words, 0x200f, 0x10, label=0)),
                                               "--hsp-version", "3.7")
                self.assertEqual((code, err), (0, ""))
                self.assertNotIn("[problem:", out)
        self.assert_marked(with_code(ax, 0x200f, 1, 0x0007, 0, 0x4004, 1), "incomplete CS expression", "--hsp-version", "3.7")
        # Only the events and the jumps read a label like that, and only an event reads the next instruction.
        self.assert_marked(with_code(ax, 0x200f, 0x17, 0x200f, 0, 0x0007, 0), "missing operands", "--hsp-version", "3.7")
        self.assert_marked(with_code(ax, 0x2008, 3, 0x200f, 0x10), "missing operands", "--hsp-version", "3.7")
        self.assert_marked(with_code(ax, 0x2008, 3, 0x0000, ord("?"), 0x200f, 0, 0x0007, 0), "missing operand", "--hsp-version", "3.7")
        self.assert_marked(with_code(ax, 0x200f, 0x17, 0x4007, 0), "missing operands", "--hsp-version", "3.7")

    def test_conditional_among_the_operands_has_no_displacement(self):
        # `else if (stat = 65)`, as the compiler writes it without a colon after the else.
        ax = (DISASM / "3.7-flow.ax").read_bytes()
        code = (0x200b, 1, 10, 0x000b, 0, 0x0000, 40, 0x000e, 3, 0x0004, 65, 0x0000, 8, 0x0000, 41, 0x200f, 0x10)
        rows = self.assert_marked(with_code(ax, *code), "conditional used as an operand at CS byte offset 0x6")
        self.assertEqual([row.split(maxsplit=5)[-1] for row in rows[1:]], ["if", "(", "stat", "65", "eq", ")", "end"])

    def test_runtime_defaults_and_dynamic_arguments(self):
        ax = (DISASM / "3.7-flow.ax").read_bytes()
        data = with_code(ax, 0x200f, 0, 1, 0,                          # goto labelvar
                         0x200f, 0x17, 1, 0,                          # run pathvar
                         0x200f, 0x18, 1, 0, 0x4000, ord("?"),         # exgoto value,,,
                         0x4000, ord("?"), 0x4007, 0,                  # label
                         0x200f, 0x10, label=0)
        code, out, err = self.run_tool("disasm", self.write(data))
        self.assertEqual(code, 0, err)
        rows = out.splitlines()
        self.assertTrue(any(row.endswith("goto (dynamic target)") for row in rows))
        self.assertTrue(any(row.endswith("run") for row in rows))
        self.assertTrue(any(row.endswith("exgoto") for row in rows))

    def test_script_reads_typed_literals_without_validating_instructions(self):
        ax = script(strings=["text", "untyped data"])
        data = with_code(ax, 0x2ffe, 0, 0x1002, 1, 0x200f, 0x17)
        path = self.write(data)
        code, out, err = self.run_tool("script", path)
        self.assertEqual(code, 0, err)
        self.assertIn("[String literals]\ntext", out.replace("\r\n", "\n"))
        self.assertIn("[Text candidates from DS]\nuntyped data", out.replace("\r\n", "\n"))
        code, out, err = self.run_tool("disasm", path)
        self.assertEqual(code, 2, err)
        self.assertRegex(out, r"run \[problem: [^]]*missing operands \(argument 1\)\]")

    def test_script_reports_the_references_that_lead_to_no_string(self):
        ax = script(strings=["text", "untyped data"])
        for words, lost in (((0x2008, 0x23, 0x0002, 1, 0x4002, 0xffff), "1 reference"),
                            ((0x2008, 0x23, 0x0002, 0xffff, 0x4002, 0xfffe, 0x4002, 0xffff), "2 references")):
            with self.subTest(lost=lost):
                code, out, err = self.run_tool("script", self.write(with_code(ax, *words)))
                self.assertEqual(code, 2)
                self.assertIn(f"the report is incomplete, with {lost} of the bytecode that no string of DS has", err)
                self.assertIn("untyped data", out)

    def test_script_rejects_truncated_token_before_overwriting_dump(self):
        path = self.write(with_code(script(), 0xa004, 1))
        dump = Path(self.folder.name) / "dump.ax"
        dump.write_bytes(b"existing output")
        code, out, err = self.run_tool("script", path, "--dump", dump)
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("incomplete CS token operand", err)
        self.assertEqual(dump.read_bytes(), b"existing output")

    def test_label_target_inside_a_token_group_is_invalid(self):
        ax = (DISASM / "3.7-flow.ax").read_bytes()
        data = with_code(ax, 0x200f, 0, 0x0007, 0, 0x2009, 0x0f, 0x0004, 7, 0x200f, 0x10, label=6)
        code, out, err = self.run_tool("disasm", self.write(data))
        self.assertEqual(code, 2)
        self.assertIn("OT[0] -> invalid CS target 0xc", out)
        self.assertIn("with 1 invalid reference, marked in it", err)

    def test_hgimg4_opcode_and_operand_remain_in_the_listing(self):
        code, out, err = self.run_tool("disasm", REVIEW / "hgimg4.ax")
        self.assertEqual(code, 2)
        self.assertIn("the listing is incomplete, with 1 unknown opcode, marked in it", err)
        rows = [line.split(maxsplit=5) for line in out.splitlines()[2:]]
        self.assertEqual(rows[0], ["00000000", "2009", "0060", "EXTCMD", "statement", "unknown opcode 0x60"])
        self.assertEqual(rows[1], ["00000004", "1004", "0001", "INUM", "single", "1"])


OPERANDS = FIXTURES / "disasm-operands"
# Each compiled source holds one call inside if 0 { ... } that omits a mandatory operand.
MISSING_OPERANDS = {
    "bload-novar": ("bload", 2), "button-nolabel": ("button", 2), "chkbox-one": ("chkbox", 2),
    "dim-none": ("dim", 1), "dirlist-novar": ("dirlist", 2), "dup-one": ("dup", 2),
    "exist-none": ("exist", 1), "getstr-one": ("getstr", 2), "mesbox-none": ("mesbox", 1),
    "newcom-none": ("newcom", 1), "notesel-none": ("notesel", 1), "poke-none": ("poke", 1),
    "split-one": ("split", 2), "strrep-two": ("strrep", 3), "title-none": ("title", 1),
}


class OperandRegressions(ToolCase):
    def test_operand_fixture_hashes(self):
        manifest = json.loads((OPERANDS / "manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(len(manifest["fixtures"]), 27)
        for name, info in (manifest["inputs"] | manifest["fixtures"]).items():
            with self.subTest(name=name):
                data = (OPERANDS / name).read_bytes()
                self.assertEqual(len(data), info["size"])
                self.assertEqual(hashlib.sha256(data).hexdigest(), info["sha256"])

    def test_compiled_calls_without_mandatory_operands_are_marked(self):
        for name, (command, argument) in MISSING_OPERANDS.items():
            with self.subTest(name=name):
                code, out, err = self.run_tool("disasm", OPERANDS / f"{name}.ax", "--hsp-version", "3.6")
                self.assertEqual(code, 2)
                self.assertIn("the listing is incomplete, with 1 instruction with operand problems, marked in it", err)
                rows = out.splitlines()[2:]
                marked = [row for row in rows if "[problem:" in row]
                self.assertEqual(len(marked), 1)
                self.assertIn(f"{command} [problem: ", marked[0])
                self.assertTrue(marked[0].endswith(f"with missing operands (argument {argument})]"))
                # The conditional skips the call, and the instructions after it stay in the listing.
                self.assertIn("if skip", rows[0])
                following = [row for row in rows[rows.index(marked[0]) + 1:] if " statement " in row]
                self.assertTrue(following[0].endswith("end"))
                self.assertNotIn("[problem:", "\n".join(following))

    def test_compiled_controls_have_no_marks(self):
        controls = sorted(path for path in OPERANDS.glob("*.ax") if path.stem not in MISSING_OPERANDS)
        self.assertEqual(len(controls), 12)
        for path in controls:
            with self.subTest(name=path.stem):
                code, out, err = self.run_tool("disasm", path, "--hsp-version", "3.6")
                self.assertEqual(code, 0, err)
                self.assertEqual(err, "")
                self.assertNotIn("[problem:", out)
                self.assertNotIn("invalid", out)

    def test_script_lists_modules_by_finfo_index(self):
        code, out, err = self.run_tool("script", DISASM / "3.6-flow.ax")
        self.assertEqual(code, 0, err)
        self.assertIn("\n".join([
            "[Modules]",
            "FINFO[0]\tfunction\ttriple",
            "FINFO[1]\tstructure\tcounterbox",
            "FINFO[2]\tcommand\t__init",
            "FINFO[3]\tcommand\tboxadd",
        ]), out.replace("\r\n", "\n"))
        for version in ("3.51", "3.6", "3.7"):
            for metadata in ("cp932", "utf8"):
                with self.subTest(version=version, metadata=metadata):
                    code, out, err = self.run_tool("script", REVIEW / f"{version}-mixed-{metadata}.ax")
                    self.assertEqual(code, 0, err)
                    self.assertIn("[Modules]\nFINFO[0]\tcommand\t試験\n", out.replace("\r\n", "\n"))

    def test_script_omits_modules_when_the_script_defines_none(self):
        code, out, err = self.run_tool("script", FIXTURES / "3.6-release.ax")
        self.assertEqual(code, 0, err)
        self.assertNotIn("[Modules]", out)
