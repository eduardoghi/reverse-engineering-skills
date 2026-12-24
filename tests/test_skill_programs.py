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


if __name__ == "__main__":
    unittest.main()
