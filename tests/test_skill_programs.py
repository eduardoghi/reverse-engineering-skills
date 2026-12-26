"""Tests for the programs that skills give to run as they are written.

Each one has to say, with a failing status, what it couldn't read, over small files made here.
"""
import os
import re
import struct
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
SKILLS = Path(__file__).resolve().parent.parent / "skills"


def block(skill, marker):
    """The one Python block or heredoc of a skill that holds the marker, without its indentation."""
    text = (SKILLS / skill / "SKILL.md").read_text(encoding="utf-8")
    blocks = [textwrap.dedent(code) for code in re.findall(r"^ *```(?:python|sh)\n(.*?)^ *```", text, re.M | re.S)]
    found = [code.split("<<'EOF'\n")[-1].split("\nEOF\n")[0] for code in blocks if marker in code]
    if len(found) != 1:
        raise LookupError(f"{len(found)} blocks of the skill hold {marker!r}")
    return found[0]


def run(code, argument):
    return subprocess.run([sys.executable, "-I", "-", str(argument)], input=code, capture_output=True, text=True,
                          timeout=60)


def pe_file(sections, directories=()):
    """A 64-bit PE file with the sections at 0x1000, 0x2000 and so on."""
    headers, body = bytearray(0x400), b""
    headers[:2], headers[0x40:0x44] = b"MZ", b"PE\0\0"
    struct.pack_into("<I", headers, 0x3C, 0x40)
    struct.pack_into("<HHIIIHH", headers, 0x44, 0x8664, len(sections), 0, 0, 0, 240, 0x22)
    struct.pack_into("<H", headers, 0x58, 0x20B)
    struct.pack_into("<QII", headers, 0x70, 0x140000000, 0x1000, 0x200)
    struct.pack_into("<II", headers, 0x90, 0x1000 * (len(sections) + 1), 0x400)
    struct.pack_into("<I", headers, 0xC4, 16)
    for index, rva, size in directories:
        struct.pack_into("<II", headers, 0xC8 + 8 * index, rva, size)
    for number, (name, data) in enumerate(sections):
        raw = data.ljust(-(-len(data) // 0x200) * 0x200, b"\0")
        struct.pack_into("<8sIIIIIIHHI", headers, 0x148 + 40 * number, name, len(data), 0x1000 * (number + 1),
                         len(raw), 0x400 + len(body), 0, 0, 0, 0, 0x60000020)
        body += raw
    return bytes(headers) + body


def importing_file(thunks=0x1080, symbols=1, delayed=True):
    """A PE file with one import and one delay import of DLLs that no system has."""
    data = bytearray(0x200 + 8 * (symbols + 1))
    struct.pack_into("<5I", data, 0, thunks, 0, 0, 0x1100, thunks)
    struct.pack_into("<8I", data, 0x40, 1, 0x1120, 0x1180, 0x10B0, 0x10A0, 0, 0, 0)
    for table in (0x80, 0xA0, 0xB0):
        struct.pack_into("<Q", data, table, 0x1140)
    if symbols > 1:  # the same ordinals in a long table after the rest
        struct.pack_into("<I", data, 0, 0x1200)
        struct.pack_into("<I", data, 16, 0x1200)
        for number in range(symbols):
            struct.pack_into("<Q", data, 0x200 + 8 * number, 0x8000000000000001)
    data[0x100:0x112] = b"eager_missing.dll\0"
    data[0x120:0x132] = b"delay_missing.dll\0"
    data[0x142:0x146] = b"run\0"
    directories = [(1, 0x1000, 40)] + [(13, 0x1040, 64)] * delayed
    return pe_file([(b".idata", bytes(data))], directories)


class SkillPrograms(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def file(self, name, data):
        path = self.folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return path

    def test_the_list_of_pe_files_names_what_it_leaves_out(self):
        code = block("dotnet-decompile", "os.walk")
        self.file("app/good.exe", pe_file([(b".text", b"\xc3")]))
        result = run(code, self.folder / "app")
        self.assertEqual((result.returncode, result.stdout, result.stderr), (0, "native x64\tgood.exe\n", ""))

        short = bytearray(pe_file([(b".text", b"\xc3")]))
        struct.pack_into("<I", short, 0xC4, 2)  # only two data directories
        self.file("app/short.exe", bytes(short))
        result = run(code, self.folder / "app")
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (0, "native x64\tgood.exe\nnative x64\tshort.exe\n", ""))
        (self.folder / "app/short.exe").unlink()

        self.file("app/text.dll", b"text")
        self.file("app/empty.dll", b"")
        result = run(code, self.folder / "app")
        self.assertEqual((result.returncode, result.stdout), (1, "native x64\tgood.exe\n"))
        self.assertIn("2 folders or files left out", result.stderr)
        self.assertIn("text.dll", result.stderr)
        self.assertIn("empty.dll", result.stderr)

        self.file("app/forged.dll", pe_file([(b".text", b"\xc3")], [(14, 0x7FFF0000, 72)]))
        result = run(code, self.folder / "app")
        self.assertEqual((result.returncode, result.stdout), (1, "native x64\tgood.exe\n"))
        self.assertIn("forged.dll", result.stderr)

        result = run(code, self.folder / "absent")
        self.assertEqual((result.returncode, result.stdout), (1, ""))
        self.assertIn("absent", result.stderr)

    def test_the_gaps_say_how_many_are_not_shown(self):
        code = block("installer-triage", '".pdata"')
        for gaps, note in ((20, ""), (25, "5 smaller gaps not shown, drop [:20] to compare builds\n")):
            with self.subTest(gaps=gaps):
                entries = b"".join(struct.pack("<III", 0x1008 + 16 * i, 0x1010 + 16 * i, 0) for i in range(gaps))
                path = self.file("gaps.exe", pe_file([(b".text", (b"A" * 8 + b"\xc3" * 8) * gaps),
                                                      (b".pdata", entries)]))
                result = run(code, path)
                self.assertEqual((result.returncode, len(result.stdout.splitlines()), result.stderr), (0, 20, note))

    def test_the_missing_imports_cover_the_delayed_ones_and_say_what_was_not_read(self):
        code = block("installer-triage", "DIRECTORY_ENTRY_IMPORT")
        result = run(code, self.file("whole.exe", importing_file()))
        self.assertEqual((result.returncode, result.stderr), (0, ""))
        self.assertEqual(result.stdout, "eager_missing.dll [b'run']\ndelay_missing.dll [b'run']\n")

        result = run(code, self.file("damaged.exe", importing_file(thunks=0xFFFFFF00)))
        self.assertEqual((result.returncode, result.stdout), (1, "delay_missing.dll [b'run']\n"))
        self.assertIn("the imports weren't read in full", result.stderr)

        result = run(code, self.file("long.exe", importing_file(symbols=9000, delayed=False)))  # past what pefile reads
        self.assertEqual(result.returncode, 1)
        self.assertIn("the imports weren't read in full", result.stderr)

    def test_the_gpu_memory_is_never_taken_for_none(self):
        # The folder stands for /proc, which only Linux has.
        code = (f"import pathlib\nreal = pathlib.Path\n"
                f"pathlib.Path = lambda path: real({str(self.folder)!r}, *path.split('/')[2:])\n"
                + block("native-memory-tracing", "drm-client-id"))
        self.file("10/fdinfo/3", b"pos:\t0\n")
        self.file("10/fdinfo/4", b"drm-client-id:\t9\ndrm-total-system0:\t2048 KiB\ndrm-total-local0:\t0\n")
        result = run(code, 10)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (0, "       9       2.0 MB\n", ""))

        self.file("10/fdinfo/5", b"drm-client-id:\t7\ndrm-engine-render:\t123 ns\n")
        result = run(code, 10)
        self.assertEqual((result.returncode, result.stdout), (1, "       9       2.0 MB\n"))
        self.assertIn("for clients 7", result.stderr)

        result = run(code, 11)  # a process that ended
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("FileNotFoundError", result.stderr)


if __name__ == "__main__":
    unittest.main()
