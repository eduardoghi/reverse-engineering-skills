"""Tests for ue-export over small paks made here.

The program needs CUE4Parse and the .NET SDK, so these tests are apart. Build it as the unreal-engine skill says,
set UE_EXPORT to it and run python tests/run_ci.py tests/ue_export.
"""
import hashlib
import os
import struct
import subprocess
import tempfile
import unittest
import zipfile
from pathlib import Path

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
PROGRAM = os.environ.get("UE_EXPORT")


def fstring(text):
    data = text.encode() + b"\0"
    return struct.pack("<i", len(data)) + data


def pak(files, size=None, encrypt=None):
    """A version 7 pak of the files. The size replaces the real one in the index, and encrypt works on the index."""
    body, records = b"", []
    for name, data in files.items():
        def entry(offset, length=len(data)):
            return struct.pack("<qqqi20sBI", offset, length, length, 0, hashlib.sha1(data).digest(), 0, 0)
        records.append(fstring(name) + entry(len(body), size or len(data)))
        body += entry(0) + data
    index = fstring("../../../") + struct.pack("<i", len(records)) + b"".join(records)
    digest = hashlib.sha1(index).digest()
    if encrypt:
        index = encrypt(index.ljust(-(-len(index) // 16) * 16, b"\0"))
    footer = struct.pack("<16sBIiqq20s", b"", bool(encrypt), 0x5A6F12E1, 7, len(body), len(index), digest)
    return body + index + footer


@unittest.skipUnless(PROGRAM, "UE_EXPORT isn't set")
class UeExport(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        self.game = self.folder / "game"
        self.game.mkdir()

    def run_it(self, *arguments, game="GAME_UE4_27", key=()):
        result = subprocess.run([PROGRAM, *key, str(self.game), game, *arguments], capture_output=True, text=True,
                                timeout=120)
        return result.returncode, result.stdout, result.stderr

    def test_a_whole_pak_comes_out_without_a_word(self):
        (self.game / "a.pak").write_bytes(pak({"G/a.txt": b"one", "/root.txt": b"two"}))
        out = self.folder / "out"
        self.assertEqual(self.run_it("raw", str(out), ".txt"), (0, "G/a.txt\n/root.txt\n", ""))
        self.assertEqual(((out / "G/a.txt").read_bytes(), (out / "root.txt").read_bytes()), (b"one", b"two"))

    def test_names_stay_inside_the_folder_and_on_one_line(self):
        (self.game / "a.pak").write_bytes(pak({"../../up.txt": b"x", "G/a\nok b\x1b[2J.txt": b"y"}))
        shown = "G/a\\x0aok b\\x1b[2J.txt"
        status, out, _ = self.run_it("list", ".txt")
        self.assertEqual((status, sorted(out.splitlines())), (0, ["../../up.txt", shown]))

        status, out, _ = self.run_it("raw", str(self.folder / "deep/er/out"), ".txt")
        self.assertEqual(status, 1)
        outside, other = sorted(out.splitlines(), key=lambda line: "up.txt" not in line)
        self.assertEqual(outside, "FAIL ../../up.txt: the name leads outside OUTDIR")
        if os.name == "nt":  # Windows takes no such name for a file
            self.assertTrue(other.startswith(f"FAIL {shown}: "), other)
        else:
            self.assertEqual(other, shown)
        self.assertFalse((self.folder / "deep/up.txt").exists())

    if os.name == "nt":
        def test_names_that_only_windows_reads_as_paths(self):
            outside = "C:\\ue-export-outside.txt"
            (self.game / "a.pak").write_bytes(pak({"G/a.txt": b"one", "..\\..\\up.txt": b"x", outside: b"x",
                                                   "G/a.txt::$DATA": b"two"}))
            out = self.folder / "deep/er/out"
            status, output, _ = self.run_it("raw", str(out), ".")
            self.assertEqual((status, sorted(output.splitlines())), (1, sorted([
                "G/a.txt",
                "FAIL ..\\..\\up.txt: the name leads outside OUTDIR",
                f"FAIL {outside}: the name leads outside OUTDIR",
                "FAIL G/a.txt::$DATA: the name has a colon, which Windows takes for a stream",
            ])))
            self.assertEqual((out / "G/a.txt").read_bytes(), b"one")
            self.assertFalse((self.folder / "deep/up.txt").exists())
            self.assertFalse(Path(outside).exists())

    def test_what_lies_past_the_end_of_a_pak_is_not_taken_for_read(self):
        (self.game / "a.pak").write_bytes(pak({"G/a.txt": b"one"}, size=4096))
        status, _, error = self.run_it("raw", str(self.folder / "out"), "a.txt")
        self.assertEqual(status, 1)
        self.assertIn("a.pak", error)

    def test_a_container_index_that_makes_no_sense_leaves_the_rest(self):
        (self.game / "a.pak").write_bytes(pak({"G/a.txt": b"one"}))
        for partition_size, block in ((0, 0), (4096, 1 << 20)):
            index = fstring("../../../") + struct.pack("<iiii", 1, -1, -1, -1) + struct.pack("<iii", -1, 0, 0)
            header = bytearray(struct.pack("<16sB3x9I", b"-==--==--==--==-", 3, 144, 0, 1, 12, 0, 32, 65536,
                                           len(index), 1).ljust(144, b"\0"))
            struct.pack_into("<B", header, 80, 8)
            struct.pack_into("<Q", header, 88, partition_size)
            blocks = block.to_bytes(5, "little") + (16).to_bytes(3, "little") + (16).to_bytes(3, "little") + b"\0"
            (self.game / "b.utoc").write_bytes(bytes(header) + blocks + index)
            (self.game / "b.ucas").write_bytes(bytes(16))
            with self.subTest(partition_size=partition_size):
                status, out, error = self.run_it("list", "a.txt")
                self.assertEqual((status, out), (1, "G/a.txt\n"), error)
                self.assertIn("b.utoc", error)

    def test_a_global_container_that_was_cut_short_is_named(self):
        (self.game / "a.pak").write_bytes(pak({"G/a.txt": b"one"}))
        header = bytearray(struct.pack("<16sB3x9I", b"-==--==--==--==-", 3, 144, 1, 1, 12, 0, 32, 65536, 0, 1)
                           .ljust(144, b"\0"))
        struct.pack_into("<Q", header, 88, 1 << 30)
        chunk = bytes(11) + b"\x05" + bytes(5) + (16).to_bytes(5, "big")  # the script objects, none of them
        block = bytes(5) + (16).to_bytes(3, "little") * 2 + b"\0"
        for name in ("global", "global_console_win"):
            for size, status in ((16, 0), (8, 1)):
                (self.game / f"{name}.utoc").write_bytes(bytes(header) + chunk + block)
                (self.game / f"{name}.ucas").write_bytes(bytes(size))
                with self.subTest(name=name, size=size):
                    result = self.run_it("list", "a.txt", game="GAME_UE5_3")
                    self.assertEqual(result[:2], (status, "G/a.txt\n"), result[2])
                    self.assertEqual(f"{name}.utoc" in result[2], bool(status), result[2])
            (self.game / f"{name}.utoc").unlink()

    def test_a_pak_in_an_apk_that_needs_a_key_is_named(self):
        (self.game / "a.pak").write_bytes(pak({"G/a.txt": b"one"}))
        with zipfile.ZipFile(self.game / "game.apk", "w") as apk:
            apk.writestr("assets/locked.pak", pak({"G/b.txt": b"two"}, encrypt=lambda index: index))
        status, out, error = self.run_it("list", ".txt")
        self.assertEqual((status, out), (1, "G/a.txt\n"))
        self.assertIn("locked.pak", error)

    def test_a_game_with_its_own_encryption_opens_with_the_key(self):
        try:
            from Crypto.Cipher import AES
        except ImportError:
            self.skipTest("needs pycryptodome")
        key = bytes(range(32))
        (self.game / "a.pak").write_bytes(pak({"G/a.txt": b"one"}, encrypt=AES.new(key, AES.MODE_ECB).encrypt))
        self.assertEqual(self.run_it("list", ".txt", game="GAME_NeedForSpeedMobile", key=("--aes", "0x" + key.hex())),
                         (0, "G/a.txt\n", ""))

    def test_a_wrong_command_line_is_refused(self):
        for arguments in ((), ("list",), ("raw", "out"), ("json", "out"), ("other", "x")):
            with self.subTest(arguments=arguments):
                status, out, error = self.run_it(*arguments)
                self.assertEqual((status, out, len(error.splitlines())), (2, "", 1))
        self.assertEqual(self.run_it("list", "x", game="UE4_27")[0], 2)
        self.assertEqual(self.run_it("list", "x", key=("--aes", "12"))[0], 2)


if __name__ == "__main__":
    unittest.main()
