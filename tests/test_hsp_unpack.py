"""Tests for bin/hsp-unpack against synthetic inputs and official HSP outputs.

The builder writes a DPMX archive and an HSP3 script with the fields the tool reads,
scrambled the way two real programs were. Run with `python3 -m unittest discover -s tests`.
"""
import hashlib
import importlib.machinery
import importlib.util
import json
import lzma
import os
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "hsp-unpack")
loader = importlib.machinery.SourceFileLoader("hsp_unpack", TOOL)
spec = importlib.util.spec_from_loader("hsp_unpack", loader)
hsp = importlib.util.module_from_spec(spec)
loader.exec_module(hsp)

HEADER_SIZE = 80
FIXTURES = Path(__file__).resolve().parent / "fixtures" / "hsp"


def segment(strings):
    """Lay out NUL-terminated strings and return the bytes with the offset of each one."""
    out = bytearray(b"\0")
    offsets = {}
    for text in strings:
        offsets[text] = len(out)
        out += text.encode("cp932") + b"\0"
    return bytes(out), offsets


def script(imports=(), strings=(), extra=b"", plugins=()):
    """A compiled script. imports holds pairs of library and function names, and plugins the flag,
    library and function of each #regcmd, which the header of HSP 3.0 and later points at."""
    names = [library for library, _ in imports] + [name for _, functions in imports for name in functions] + list(strings)
    names += [name for _, library, function in plugins for name in (library, function)]
    data, offsets = segment(names)
    libraries = b"".join(struct.pack("<iiii", 0, offsets[library], 0, 0) for library, _ in imports)
    functions = b""
    for index, (_, called) in enumerate(imports):
        for name in called:
            functions += struct.pack("<hhiiiiii", index, 0, 0, 0, offsets[name], 0, 0, 0)
    # The script's own functions have a negative index and must not be listed.
    functions += struct.pack("<hhiiiiii", -1, 0, 0, 0, 0, 0, 0, 0)
    code = b"\x00" * 16 + extra
    sections = [code, data, b"", b"", libraries, functions]
    hpidat = b"".join(struct.pack("<hhii", flag, 0, offsets[library], offsets[function]) + bytes(4)
                      for flag, library, function in plugins)
    header = HEADER_SIZE + (16 if plugins else 0)
    words = [0] * 20
    position = header
    for field, body in zip((4, 6, 8, 10, 12, 14), sections):
        words[field] = position
        words[field + 1] = len(body)
        position += len(body)
    words[1] = 0x360
    words[3] = position + len(hpidat)
    body = struct.pack("<20I", *words)
    if plugins:
        # pt_hpidat, the size of HPIDAT in bytes, max_varhpi, bootoption and runtime.
        body += struct.pack("<IhhII", position, len(hpidat), 0, 0, 0)
    return b"HSP3" + body[4:] + b"".join(sections) + hpidat


def scramble(plain, xor_key, add_key, sign):
    out = bytearray()
    previous = 0
    for value in plain:
        difference = (sign * (value - previous)) & 0xFF
        out.append(((difference - add_key) & 0xFF) ^ xor_key)
        previous = value
    return bytes(out)


def program(files, runtime=b"MZ runtime", encrypted=()):
    """A runtime with an archive appended. files holds pairs of name and bytes, and the script and
    the names in encrypted get the flag of #epack, as the compiler sets it."""
    table = bytearray()
    body = bytearray()
    for name, blob in files:
        flag = 1 if name.endswith(".ax") or name in encrypted else 0
        table += name.encode("latin1").ljust(16, b"\0") + struct.pack("<iIII", -1, flag, len(body), len(blob))
        body += blob
    return runtime + b"DPMX" + struct.pack("<III", 16 + len(table), len(files), 0) + bytes(table) + bytes(body)


class ToolCase(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)

    def write(self, data):
        path = os.path.join(self.folder.name, "keygen.exe")
        with open(path, "wb") as output:
            output.write(data)
        return path

    def run_tool(self, *args):
        env = dict(os.environ, PYTHONIOENCODING="utf-8")
        result = subprocess.run([sys.executable, TOOL, *args], capture_output=True, env=env, timeout=60)
        return result.returncode, result.stdout.decode("utf-8"), result.stderr.decode("utf-8")


class OfficialBuilds(ToolCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = json.loads((FIXTURES / "manifest.json").read_text(encoding="utf-8"))

    def assert_file_info(self, data, info):
        self.assertEqual(len(data), info["size"])
        self.assertEqual(hashlib.sha256(data).hexdigest(), info["sha256"])

    def test_fixture_hashes(self):
        files = dict(self.manifest["inputs"])
        for release in self.manifest["releases"].values():
            files.update(release["artifacts"])
        for name, info in files.items():
            with self.subTest(file=name):
                self.assert_file_info((FIXTURES / name).read_bytes(), info)

    def test_trimmed_executables_keep_the_metadata_and_overlays(self):
        for version, release in self.manifest["releases"].items():
            with self.subTest(version=version):
                data = lzma.decompress((FIXTURES / f"{version}-trimmed.xz").read_bytes())
                layout = release["executable_layout"]
                startup = layout["startup_offset"]
                startup_end = startup + layout["startup"]["size"]
                overlay = layout["overlay_offset"]
                self.assertFalse(any(data[:startup]))
                self.assertFalse(any(data[startup_end:overlay]))
                self.assert_file_info(data[startup:startup_end], layout["startup"])
                self.assert_file_info(data[overlay:], layout["overlay"])
                self.assertEqual(data[overlay:overlay + 4], release["format"].encode("ascii"))

    def test_dpmx_list_and_extract_match_the_compiler_inputs(self):
        plain_file = (FIXTURES / "src" / "plain.txt").read_bytes()
        private_file = (FIXTURES / "src" / "private.txt").read_bytes()
        for version in ("3.51", "3.6"):
            release = self.manifest["releases"][version]
            ax = (FIXTURES / release["packed_script"]).read_bytes()
            exe = lzma.decompress((FIXTURES / f"{version}-trimmed.xz").read_bytes())
            for path in (self.write(exe), FIXTURES / f"{version}-standalone.dpm"):
                with self.subTest(version=version, archive=Path(path).name):
                    code, out, err = self.run_tool("list", path)
                    self.assertEqual(code, 0, err)
                    self.assertEqual(out.splitlines(), [
                        f"{len(plain_file)}\tplain.txt",
                        f"{len(private_file)}\tprivate.txt\tencrypted",
                        f"{len(ax)}\tstart.ax\tencrypted",
                    ])
                    with tempfile.TemporaryDirectory(dir=self.folder.name) as target:
                        code, _, err = self.run_tool("extract", path, target)
                        self.assertEqual(code, 0, err)
                        self.assertEqual((Path(target) / "plain.txt").read_bytes(), plain_file)
                        self.assertEqual((Path(target) / "start.ax").read_bytes(), ax)
                        stored = (Path(target) / "private.txt.encrypted").read_bytes()
                        self.assertEqual(len(stored), len(private_file))
                        self.assertNotEqual(stored, private_file)

    def test_official_dpm2_is_reported(self):
        exe = lzma.decompress((FIXTURES / "3.7-trimmed.xz").read_bytes())
        for path in (self.write(exe), FIXTURES / "3.7-standalone.dpm", FIXTURES / "3.7-plainpack.dpm"):
            with self.subTest(archive=Path(path).name):
                code, _, err = self.run_tool("list", path)
                self.assertEqual(code, 2)
                self.assertIn("DPM2 archive, the format of HSP 3.7", err)

    def test_standalone_ax_lists_dlls_plugins_and_com(self):
        dump = Path(self.folder.name) / "dump.ax"
        for path in sorted(FIXTURES.glob("*-*.ax")):
            with self.subTest(file=path.name):
                code, out, err = self.run_tool("script", path, "--dump", dump)
                self.assertEqual(code, 0, err)
                imports, com, strings = out.replace("\r\n", "\n").strip().split("\n\n")
                self.assertEqual(imports.splitlines(), [
                    "[Imports]",
                    "kernel32.dll\tSleep",
                    "fixture-plugin.dll\t#regcmd _fixture_init@4 (loaded at start)",
                ])
                self.assertEqual(com.splitlines(), [
                    "[COM]",
                    "IID {44434241-4645-4847-494A-4B4C4D4E4F50}\tProgID Scripting.Dictionary\tvtable slot 2",
                    "IID {00020400-0000-0000-C000-000000000046}\tCLSID {0002DF01-0000-0000-C000-000000000046}"
                    "\tvtable slot 6",
                    "IID {00000000-0000-0000-C000-000000000046}",
                ])
                self.assertIn("HSP fixture", strings.splitlines())
                self.assertIn("Scripting.Dictionary", strings.splitlines())
                self.assertNotIn("ABCDEFGHIJKLMNOP", strings)
                self.assertNotIn("FHSP fixture", strings)
                self.assertNotIn("fixture_invoke", out)
                self.assertNotIn("fixture_release", out)
                self.assertEqual(dump.read_bytes(), path.read_bytes())

    def test_dpmx_script_report_matches_the_standalone_ax(self):
        for version in ("3.51", "3.6"):
            with self.subTest(version=version):
                ax = FIXTURES / self.manifest["releases"][version]["packed_script"]
                code, expected, err = self.run_tool("script", ax)
                self.assertEqual(code, 0, err)
                data = lzma.decompress((FIXTURES / f"{version}-trimmed.xz").read_bytes())
                code, out, err = self.run_tool("script", self.write(data))
                self.assertEqual(code, 0, err)
                self.assertEqual(out, expected)

    def test_utf8_ax_uses_the_encoding_declared_in_the_header(self):
        data = bytearray((FIXTURES / "3.7-release.ax").read_bytes())
        boot_option, = struct.unpack_from("<I", data, 88)
        struct.pack_into("<I", data, 88, boot_option | 0x20000)
        start = data.index(b"HSP fixture\0")
        data[start:start + 11] = "\u3042\u3044\u3046ok".encode("utf-8")
        code, out, err = self.run_tool("script", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn("\u3042\u3044\u3046ok", out.splitlines())


class Decoding(unittest.TestCase):
    def test_every_kind_of_key_comes_back(self):
        plain = script([("USER32.DLL", ["GetParent"])], ["hello there"])
        for xor_key, add_key, sign in ((13, 186, -1), (11, 160, -1), (114, 199, 1), (0, 0, 1), (255, 255, -1)):
            with self.subTest(xor_key=xor_key, add_key=add_key, sign=sign):
                self.assertEqual(hsp.decode_script(scramble(plain, xor_key, add_key, sign)), plain)

    def test_plain_script_is_returned_as_is(self):
        plain = script()
        self.assertEqual(hsp.decode_script(plain), plain)

    def test_wrong_size_in_the_header_is_refused(self):
        plain = bytearray(script())
        struct.pack_into("<I", plain, 12, 1)
        with self.assertRaisesRegex(hsp.HspError, "doesn't decode"):
            hsp.decode_script(scramble(bytes(plain), 13, 186, -1))

    def test_data_that_isnt_a_script_is_refused(self):
        with self.assertRaisesRegex(hsp.HspError, "doesn't decode"):
            hsp.decode_script(bytes(range(200)))

    def test_short_script_is_refused(self):
        with self.assertRaisesRegex(hsp.HspError, "too short"):
            hsp.decode_script(b"\x01\x02")


class Commands(ToolCase):
    def sample(self):
        plain = script([("BASSMOD.dll", ["BASSMOD_Init", "BASSMOD_Free"]), ("R2RJUCE.dll", ["GetMD5A"])], ["Input your name", "Generate"])
        return program([("bg.bmp", b"BM" + bytes(50)), ("start.ax", scramble(plain, 13, 186, -1))]), plain

    def test_list_prints_size_and_name(self):
        code, out, err = self.run_tool("list", self.write(self.sample()[0]))
        self.assertEqual(code, 0, err)
        self.assertIn("52\tbg.bmp", out)
        self.assertIn("\tstart.ax", out)

    def test_script_prints_imports_by_library(self):
        code, out, err = self.run_tool("script", self.write(self.sample()[0]))
        self.assertEqual(code, 0, err)
        lines = out.replace("\r\n", "\n").split("\n")
        self.assertIn("BASSMOD.dll\tBASSMOD_Init\tBASSMOD_Free", lines)
        self.assertIn("R2RJUCE.dll\tGetMD5A", lines)
        self.assertIn("Input your name", lines)

    def test_library_with_no_functions_is_still_listed(self):
        plain = script([("wininet.dll", [])])
        path = self.write(program([("start.ax", plain)]))
        code, out, err = self.run_tool("script", path)
        self.assertEqual(code, 0, err)
        self.assertIn("wininet.dll", out)

    def test_dump_writes_the_decoded_script(self):
        data, plain = self.sample()
        dump = os.path.join(self.folder.name, "start.bin")
        code, out, err = self.run_tool("script", self.write(data), "--dump", dump)
        self.assertEqual(code, 0, err)
        with open(dump, "rb") as source:
            self.assertEqual(source.read(), plain)

    def test_extract_decodes_the_script(self):
        data, plain = self.sample()
        target = os.path.join(self.folder.name, "out")
        code, out, err = self.run_tool("extract", self.write(data), target)
        self.assertEqual(code, 0, err)
        with open(os.path.join(target, "start.ax"), "rb") as source:
            self.assertEqual(source.read(), plain)
        with open(os.path.join(target, "bg.bmp"), "rb") as source:
            self.assertEqual(source.read(), b"BM" + bytes(50))

    def test_names_cant_leave_the_output(self):
        data = program([("..\\..\\evil.txt", b"x"), ("../up.txt", b"y")])
        target = os.path.join(self.folder.name, "out")
        code, out, err = self.run_tool("extract", self.write(data), target)
        self.assertEqual(code, 0, err)
        self.assertEqual(len(os.listdir(target)), 2)
        self.assertFalse(os.path.exists(os.path.join(self.folder.name, "evil.txt")))
        self.assertFalse(os.path.exists(os.path.join(self.folder.name, "up.txt")))

    def test_windows_device_names_are_renamed(self):
        for name in ("CON", "con.txt", "NUL .txt", "CONIN$", "COM1", "LPT9.dat", "COM¹"):
            with self.subTest(name=name):
                self.assertEqual(hsp.safe_name(name), "_" + name)
        self.assertEqual(hsp.safe_name("CONSOLE.txt"), "CONSOLE.txt")

    def test_device_names_are_written_as_files(self):
        target = os.path.join(self.folder.name, "out")
        code, out, err = self.run_tool("extract", self.write(program([("NUL", b"x"), ("con.txt", b"y")])), target)
        self.assertEqual(code, 0, err)
        self.assertEqual(sorted(os.listdir(target)), ["_NUL", "_con.txt"])

    def test_entries_with_one_name_are_all_kept(self):
        data = program([("bg.bmp", b"one"), ("BG.BMP", b"two"), ("bg/bmp", b"three"), ("bg_bmp", b"four")])
        target = os.path.join(self.folder.name, "out")
        code, out, err = self.run_tool("extract", self.write(data), target)
        self.assertEqual(code, 0, err)
        kept = set()
        for name in os.listdir(target):
            with open(os.path.join(target, name), "rb") as source:
                kept.add(source.read())
        self.assertEqual(kept, {b"one", b"two", b"three", b"four"})

    def test_plugins_of_regcmd_are_listed_with_the_imports(self):
        # The runtime loads each one and calls its function before the first instruction.
        plain = script([("kernel32.dll", ["Sleep"])], plugins=[(0, "evilplugin.dll", "_hsp3hpi_init@4"), (0, "ab", "f")])
        code, out, err = self.run_tool("script", self.write(program([("start.ax", scramble(plain, 13, 186, -1))])))
        self.assertEqual(code, 0, err)
        section = out.replace("\r\n", "\n").split("\n\n")[0].split("\n")
        self.assertEqual(section, ["[Imports]", "kernel32.dll\tSleep", "evilplugin.dll\t#regcmd _hsp3hpi_init@4 (loaded at start)",
                                   "ab\t#regcmd f (loaded at start)"])

    def test_file_encrypted_with_epack_is_marked_and_kept_apart(self):
        data = program([("secret.bin", b"\xc2\x82\x19\x76"), ("plain.txt", b"text"), ("start.ax", script())],
                       encrypted=["secret.bin"])
        path = self.write(data)
        code, out, err = self.run_tool("list", path)
        self.assertEqual(code, 0, err)
        self.assertEqual(out.replace("\r\n", "\n").split("\n")[:2], ["4\tsecret.bin\tencrypted", "4\tplain.txt"])
        target = os.path.join(self.folder.name, "out")
        code, out, err = self.run_tool("extract", path, target)
        self.assertEqual(code, 0, err)
        self.assertEqual(sorted(os.listdir(target)), ["plain.txt", "secret.bin.encrypted", "start.ax"])
        self.assertIn("secret.bin is encrypted with #epack and was written as stored", out)

    def test_encrypted_file_is_named_where_it_was_written(self):
        # A plain file already takes the name with the suffix, so the encrypted one gets another.
        data = program([("x.encrypted", b"plain"), ("x", b"packed")], encrypted=["x"])
        target = os.path.join(self.folder.name, "out")
        code, out, err = self.run_tool("extract", self.write(data), target)
        self.assertEqual(code, 0, err)
        self.assertIn("x is encrypted with #epack and was written as stored, as x.encrypted~2", out)
        with open(os.path.join(target, "x.encrypted~2"), "rb") as source:
            self.assertEqual(source.read(), b"packed")

    def test_control_characters_are_escaped(self):
        plain = script(strings=["red\x1b[31m"])
        code, out, err = self.run_tool("script", self.write(program([("start.ax", plain)])))
        self.assertEqual(code, 0, err)
        self.assertNotIn("\x1b", out)
        self.assertIn("\\u001b[31m", out)


class Failures(ToolCase):
    def test_com_references_outside_their_tables_are_refused(self):
        original = (FIXTURES / "3.7-release.ax").read_bytes()
        ds_size, = struct.unpack_from("<I", original, 28)
        libs, _, functions, _ = struct.unpack_from("<4I", original, 48)
        for fmt, offset, value, message in (
            ("<i", libs + 16 + 4, ds_size - 15, "a COM IID runs past"),
            ("<i", libs + 16 + 12, ds_size, "a COM class reference"),
            ("<h", functions + 28, 0, "a COM function refers to an invalid interface"),
        ):
            with self.subTest(message=message):
                data = bytearray(original)
                struct.pack_into(fmt, data, offset, value)
                dump = Path(self.folder.name) / "dump.ax"
                code, out, err = self.run_tool("script", self.write(data), "--dump", dump)
                self.assertEqual(code, 2)
                self.assertEqual(out, "")
                self.assertIn(message, err)
                self.assertFalse(dump.exists())

    def test_short_standalone_ax_is_refused(self):
        code, _, err = self.run_tool("script", self.write(b"HSP3"))
        self.assertEqual(code, 2)
        self.assertIn("too short to hold a header", err)

    def test_not_an_hsp_program(self):
        code, out, err = self.run_tool("list", self.write(b"MZ" + bytes(4096)))
        self.assertEqual(code, 2)
        self.assertIn("no DPMX archive", err)

    def test_archive_of_hsp_3_7_is_named(self):
        # HFPHED, the FPACK header of HSP 3.7, with a file count and its string and file tables.
        pack = b"DPM2" + struct.pack("<iiiiiii", 3, 0x80, 0xb0, 0x1f, 0, 0, 0) + bytes(0x100)
        code, out, err = self.run_tool("list", self.write(b"MZ runtime" + pack))
        self.assertEqual(code, 2)
        self.assertIn("DPM2 archive, the format of HSP 3.7", err)

    def test_the_id_elsewhere_in_the_runtime_is_skipped(self):
        # Three entries and a table size that doesn't fit them, so this can't be the archive.
        decoy = b"DPMX" + struct.pack("<III", 20, 3, 0) + bytes(120)
        data = program([("bg.bmp", b"BM")], runtime=b"MZ" + decoy)
        code, out, err = self.run_tool("list", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertEqual(out.replace("\r\n", "\n"), "2\tbg.bmp\n")

    def test_entry_past_the_end_is_refused(self):
        data = bytearray(program([("bg.bmp", b"BM")]))
        position = data.index(b"bg.bmp") + 28
        struct.pack_into("<I", data, position, 1 << 30)
        code, out, err = self.run_tool("list", self.write(bytes(data)))
        self.assertEqual(code, 2)
        self.assertIn("past the end", err)

    def test_archive_without_a_script(self):
        code, out, err = self.run_tool("script", self.write(program([("bg.bmp", b"BM")])))
        self.assertEqual(code, 2)
        self.assertIn("no compiled script", err)

    def test_section_past_the_end_is_refused(self):
        plain = bytearray(script())
        struct.pack_into("<I", plain, 6 * 4, 1 << 30)
        code, out, err = self.run_tool("script", self.write(program([("start.ax", bytes(plain))])))
        self.assertEqual(code, 2)
        self.assertIn("past the end", err)


if __name__ == "__main__":
    unittest.main()
