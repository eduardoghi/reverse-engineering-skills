"""Tests for how the Python tools write their output, which is UTF-8 on every system and ends with status
141 when the reader of it stops early.

Each tool gets an input with text outside of ASCII, built with the helpers of its own tests. pe-stacks takes
the names of its report from export tables, which pefile only reads in ASCII, so it is checked for the reader
and the streams alone. It runs a stand-in for perf, a shell script, so its case exists on Linux only. Run with
`python3 -m unittest discover -s tests`.
"""
import json
import os
import struct
import subprocess
import sys
import tempfile
import unittest

from test_hsp_unpack import program, scramble, script
from test_inno_unpack import FileSpec, build
from test_kismet_trace import at, call, string
from test_nsis_script import CREATE_DIR, header, installer
from test_ue_data import Gvas, fstring, locres

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
BIN = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin")
TEXT = "Ol\u00e1"


def write(folder, name, data):
    path = os.path.join(folder, name)
    with open(path, "wb") as output:
        output.write(data)
    return path


def pe_stacks_case(folder):
    """A recording of one sample, read by a stand-in perf."""
    from test_pe_stacks import build as build_dll

    dll = os.path.join(folder, "hot.dll")
    addresses = build_dll(dll)
    maps = write(folder, "maps", f"10000000-10003000 r-xp 00000000 08:01 1 {dll}\n".encode())
    stack = struct.pack("<I", addresses["after_call_eax"])
    event = bytes(16) + struct.pack("<Q", len(stack)) + stack
    dump = "".join(".  %04x:  %s  ....\n" % (start, " ".join("%02x" % b for b in event[start:start + 16]))
                   for start in range(0, len(event), 16))
    text = ("\n. ... raw event: size %d bytes\n%s\n5000000000 0x10 [0x40]: PERF_RECORD_SAMPLE(IP, 0x2):"
            " 1/1: %#x period: 1 addr: 0\n... ustack: size %d, offset 0x18\n"
            % (len(event), dump, addresses["hot_leaf"], len(stack)))
    recorded = write(folder, "dump.txt", text.encode())
    perf = write(folder, "perf", f"#!/bin/sh\nexec cat '{recorded}'\n".encode())
    os.chmod(perf, 0o755)
    return ["pe-stacks", "--maps", maps, recorded]


def cases(folder):
    """The command line of each tool but pe-stacks, for an input whose report has text outside of ASCII."""
    export = [{"Type": "Function", "Name": "Greet", "ScriptBytecode": [
        at(0, call("PrintString", {"Token": "EX_Self"}, string(TEXT))),
        at(9, {"Token": "EX_Return", "Expression": {"Token": "EX_Nothing"}}),
        at(11, {"Token": "EX_EndOfScript"})]}]
    plain = script(strings=["\u30c6\u30b9\u30c8"])
    save = Gvas(package=522, custom_versions=True, inner_array_tag=True)
    body = save.tag("Name", "StrProperty", fstring(TEXT)) + fstring("None") + struct.pack("<i", 0)
    return [
        ["hsp-unpack", "script", write(folder, "hsp.exe", program([("start.ax", scramble(plain, 13, 186, -1))]))],
        ["inno-unpack", "list", write(folder, "inno.exe", build(files=[FileSpec("{app}\\" + TEXT + ".txt", b"a")]))],
        ["kismet-trace", "list", write(folder, "export.json", json.dumps(export).encode())],
        ["nsis-script", write(folder, "nsis.exe", installer(header([(CREATE_DIR, TEXT)]), "stored"))],
        ["ue-locres", write(folder, "text.locres", locres(2))],
        ["ue-save", "props", write(folder, "save.sav", save.head() + body)],
    ]


class Output(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        cls.text_cases = cases(cls.folder.name)
        pe_stacks = [pe_stacks_case(cls.folder.name)] if sys.platform.startswith("linux") else []
        cls.cases = cls.text_cases + pe_stacks

    def environment(self, **extra):
        # Without coercion and without the UTF-8 mode, the C locale gives ASCII on Linux. On Windows a pipe
        # gives the ANSI code page.
        kept = {key: value for key, value in os.environ.items()
                if key not in ("PYTHONIOENCODING", "PYTHONUTF8", "PYTHONUNBUFFERED", "LANG") and not key.startswith("LC_")}
        kept["PATH"] = self.folder.name + os.pathsep + kept.get("PATH", "")
        return kept | {"LC_ALL": "C", "PYTHONCOERCECLOCALE": "0", "PYTHONUTF8": "0", "PYTHONHASHSEED": "0"} | extra

    def start(self, case, **env):
        return subprocess.Popen([sys.executable, os.path.join(BIN, case[0]), *case[1:]], stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, env=self.environment(**env))

    def output(self, case, **env):
        with self.start(case, **env) as process:
            out, err = process.communicate(timeout=60)
        return process.returncode, out, err

    def utf8_report(self, case):
        code, out, _ = self.output(case, PYTHONIOENCODING="utf-8")
        report = out.decode("utf-8")
        self.assertEqual(code, 0, report)
        self.assertFalse(report.isascii(), "the input has to give text outside of ASCII")
        return report

    def test_output_is_utf8_whatever_the_locale(self):
        for case in self.text_cases:
            with self.subTest(case[0]):
                self.utf8_report(case)
                self.assertEqual(self.output(case), self.output(case, PYTHONIOENCODING="utf-8"))

    def test_an_encoding_asked_for_is_kept(self):
        for case in self.text_cases:
            with self.subTest(case[0]):
                report = self.utf8_report(case)
                self.assertEqual(self.output(case, PYTHONIOENCODING="cp1252")[1],
                                 report.encode("cp1252", "backslashreplace"))

    def test_an_error_handler_alone_leaves_utf8(self):
        for case in self.text_cases:
            with self.subTest(case[0]):
                report = self.utf8_report(case)
                self.assertEqual(self.output(case, PYTHONIOENCODING=":replace")[1], report.encode("utf-8"))
                self.assertEqual(self.output(case, PYTHONIOENCODING="ascii:")[1],
                                 report.encode("ascii", "backslashreplace"))

    def test_an_error_message_is_not_lost_to_the_handler(self):
        # Python itself keeps the handler of stderr whatever PYTHONIOENCODING asks for. The UTF-8 mode is for the
        # letter to reach the message, since the C locale gives the tool the bytes of the name.
        missing = os.path.join(self.folder.name, TEXT)
        for case in self.text_cases:
            with self.subTest(case[0]):
                code, _, err = self.output([*case[:-1], missing], PYTHONIOENCODING="ascii:strict", PYTHONUTF8="1")
                self.assertIn(os.path.basename(self.folder.name).encode(), err, "it doesn't name the file")
                self.assertEqual(code, self.output([*case[:-1], missing])[0])

    def test_a_reader_that_stops_early_is_not_an_error(self):
        # Unbuffered output fails inside the tool, and buffered output only when it is flushed at the end.
        for case in self.cases:
            for unbuffered in ("", "1"):
                with self.subTest(case[0], unbuffered=unbuffered):
                    expected = self.output(case, PYTHONUNBUFFERED=unbuffered)[2]
                    with self.start(case, PYTHONUNBUFFERED=unbuffered) as process:
                        process.stdout.close()
                        self.assertEqual((process.stderr.read(), process.wait(timeout=60)), (expected, 141))

    if os.name == "posix":
        def test_a_stream_that_the_caller_closed_is_not_an_error(self):
            for case in self.cases:
                with self.subTest(case[0]):
                    command = [sys.executable, os.path.join(BIN, case[0]), *case[1:]]
                    result = subprocess.run(["/bin/sh", "-c", 'exec "$@" >&- 2>&-', "sh", *command],
                                            env=self.environment(), timeout=60)
                    self.assertEqual(result.returncode, 0)


if __name__ == "__main__":
    unittest.main()
