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

HEADER_SIZE = 112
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
    libraries = b"".join(struct.pack("<iiii", 1, offsets[library], 0, -1) for library, _ in imports)
    functions = b""
    for index, (_, called) in enumerate(imports):
        for name in called:
            functions += struct.pack("<hhiiiiii", index, -3, 0, 0, offsets[name], 0, 0, 0)
    # The script's own functions have a negative index and must not be listed.
    functions += struct.pack("<hhiiiiii", -1, 0, 0, 0, 0, 0, 0, 0)
    code = b"\x00" * 16 + extra
    sections = [code, data, b"", b"", libraries, functions]
    hpidat = b"".join(struct.pack("<hhii", flag, 0, offsets[library], offsets[function]) + bytes(4)
                      for flag, library, function in plugins)
    words = [0] * 20
    position = HEADER_SIZE
    for field, body in zip((4, 6, 8, 10, 12, 14), sections):
        words[field] = position
        words[field + 1] = len(body)
        position += len(body)
    words[1] = 0x360
    words[3] = position + len(hpidat)
    body = struct.pack("<20I", *words)
    body += struct.pack("<Ihh6I", position, len(hpidat), 0, 0, 0, HEADER_SIZE, 0,
                        position + len(hpidat), 0)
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
                imports, com, literals, candidates = out.replace("\r\n", "\n").strip().split("\n\n")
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
                self.assertIn("HSP fixture", literals.splitlines())
                self.assertNotIn("Scripting.Dictionary", literals + candidates)
                self.assertNotIn("ABCDEFGHIJKLMNOP", literals + candidates)
                self.assertNotIn("FHSP fixture", literals + candidates)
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

    def test_official_ax_encoding(self):
        directory = FIXTURES / "encoding"
        manifest = json.loads((directory / "manifest.json").read_text(encoding="utf-8"))
        for name, info in manifest["inputs"].items():
            self.assert_file_info((directory / name).read_bytes(), info)
        expected = "日本語のサンプル"
        for name, info in manifest["fixtures"].items():
            path = directory / name
            self.assert_file_info(path.read_bytes(), info)
            stored_encoding = "cp932" if "-cp932-" in name else "utf-8"
            encoded = expected.encode(stored_encoding)
            for encoding, text in (
                ("auto", expected),
                ("cp932", encoded.decode("cp932", "replace")),
                ("utf-8", encoded.decode("utf-8", "replace")),
            ):
                with self.subTest(file=name, encoding=encoding):
                    dump = Path(self.folder.name) / "utf8.ax"
                    code, out, err = self.run_tool("script", path, "--encoding", encoding, "--dump", dump)
                    self.assertEqual(code, 0, err)
                    self.assertIn(text, out.splitlines())
                    if encoding == "auto" and stored_encoding == "cp932":
                        self.assertIn("the AX suggests UTF-8 but typed DS strings fit only CP932", err)
                    else:
                        self.assertEqual(err, "")
                    self.assertEqual(dump.read_bytes(), path.read_bytes())

    def test_official_ax_extra_options(self):
        directory = FIXTURES / "metadata"
        for line in (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
            digest, filename = line.split(maxsplit=1)
            self.assertEqual(hashlib.sha256((directory / filename).read_bytes()).hexdigest(), digest)
        for release in ("3.6", "3.7"):
            with self.subTest(release=release):
                ax = directory / release / "review-options.ax"
                dump = Path(self.folder.name) / "options.ax"
                code, out, err = self.run_tool("script", ax, "--dump", dump)
                self.assertEqual(code, 0, err)
                self.assertIn("first string", out.splitlines())
                self.assertEqual(dump.read_bytes(), ax.read_bytes())

    def test_official_com_and_ds_candidate_report(self):
        ax = FIXTURES / "metadata" / "3.7" / "review-ds.ax"
        code, out, err = self.run_tool("script", ax)
        self.assertEqual(code, 0, err)
        self.assertIn("\tProgID 0002DF01-0000-0000-C000-000000000046", out)
        self.assertNotIn("\tCLSID", out)
        self.assertIn("[String literals]\nnormal string", out)
        self.assertNotIn("ABCDEFGH", out)

    def test_encoding_option_also_applies_to_packed_ax(self):
        data = (FIXTURES / "encoding" / "3.6-utf8-unmarked.ax").read_bytes()
        packed = program([("start.ax", scramble(data, 13, 186, -1))])
        code, out, err = self.run_tool("script", self.write(packed), "--encoding", "utf-8")
        self.assertEqual(code, 0, err)
        self.assertIn("日本語のサンプル", out.splitlines())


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

    def test_dll_wildcards_and_legacy_function_type(self):
        plain = bytearray(script([("a.dll", ["proc"]), ("b.dll", ["other"])]))
        libs, _, functions = struct.unpack_from("<III", plain, 48)
        struct.pack_into("<i", plain, libs + 4, -1)
        struct.pack_into("<h", plain, functions + 2, -5)
        struct.pack_into("<i", plain, functions + 12, -1)
        code, out, err = self.run_tool("script", self.write(plain))
        self.assertEqual(code, 0, err)
        self.assertIn("<dynamic library>\t<dynamic export>", out.splitlines())
        self.assertIn("b.dll\tother", out.splitlines())

    def test_non_dll_library_types_do_not_create_imports(self):
        plain = bytearray(script([("a.dll", []), ("b.dll", [])]))
        libs, = struct.unpack_from("<I", plain, 48)
        struct.pack_into("<i", plain, libs, 0)
        struct.pack_into("<i", plain, libs + 16, 3)
        code, out, err = self.run_tool("script", self.write(plain))
        self.assertEqual(code, 0, err)
        self.assertEqual(out.splitlines()[:3], ["[Imports]", "", "[Text candidates from DS]"])

    def test_com_class_is_classified_by_guid_syntax(self):
        ax = (FIXTURES / "3.7-release.ax").read_bytes()
        clsid = b"{0002DF01-0000-0000-C000-000000000046}"
        for new, kind in ((clsid, "CLSID"),
                          (b"{Z002DF01-0000-0000-C000-000000000046}", "ProgID"),
                          (clsid[1:-1], "ProgID")):
            with self.subTest(value=new):
                code, out, err = self.run_tool("script", self.write(ax.replace(clsid, new.ljust(len(clsid), b"\0"))))
                self.assertEqual(code, 0, err)
                self.assertIn(f"\t{kind} {new.decode('ascii')}\tvtable slot 6", out)

    def test_auto_reports_ambiguity_when_both_decodings_are_valid(self):
        data = bytearray(script(strings=["text"]))
        offset = data.index(b"text\0")
        raw = "éé".encode("utf-8")
        data[offset:offset + 4] = raw
        for boot_option, encoding in ((0, "cp932"), (0x20000, "utf-8")):
            with self.subTest(boot_option=boot_option):
                struct.pack_into("<I", data, 88, boot_option)
                code, out, err = self.run_tool("script", self.write(data))
                self.assertEqual(code, 0, err)
                self.assertIn(raw.decode(encoding), out.splitlines())
                self.assertIn("ambiguous AX encoding", err)
                self.assertIn(f"Using {encoding}", err)
        code, out, err = self.run_tool("script", self.write(data), "--encoding", "cp932")
        self.assertEqual(code, 0, err)
        self.assertIn(raw.decode("cp932"), out.splitlines())
        self.assertEqual(err, "")

    def test_auto_ignores_binary_fragments_excluded_from_the_report(self):
        # HSP 3.7 stored this UTF-8 string next to a double in DS.
        raw = "éé".encode("utf-8")
        number = bytes.fromhex("a6 00 00 00 00 00 00 44")
        data = bytearray(script(strings=["text", "1234567"]))
        offset = data.index(b"text\0" + b"1234567\0")
        replacement = raw + b"\0" + number
        data[offset:offset + len(replacement)] = replacement
        struct.pack_into("<I", data, 88, 0x20000)

        path = self.write(data)
        code, out, err = self.run_tool("script", path)
        self.assertEqual(code, 0, err)
        self.assertEqual(out.split("[Text candidates from DS]", 1)[1].splitlines()[1:], ["éé"])
        self.assertIn("ambiguous AX encoding", err)
        self.assertIn("Using utf-8", err)

        code, out, err = self.run_tool("script", path, "--encoding", "cp932")
        self.assertEqual(code, 0, err)
        self.assertIn(raw.decode("cp932"), out.splitlines())
        self.assertEqual(err, "")

    def test_auto_warns_if_neither_encoding_fits_all_fragments(self):
        data = script(strings=["text"]).replace(b"text\0", b"\x810xx\0")
        code, out, err = self.run_tool("script", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn(b"\x810xx".decode("cp932", "replace"), out.splitlines())
        self.assertIn("fit neither CP932 nor UTF-8", err)

    def test_utf8_boot_flag_does_not_override_valid_cp932(self):
        data = bytearray(script(strings=["日本語"]))
        struct.pack_into("<I", data, 88, 0x20000)
        code, out, err = self.run_tool("script", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn("日本語", out.splitlines())
        self.assertIn("the AX suggests UTF-8 but DS text candidates fit only CP932", err)

    def test_vtable_slot_zero_is_a_method(self):
        data = bytearray((FIXTURES / "3.7-release.ax").read_bytes())
        functions, = struct.unpack_from("<I", data, 56)
        struct.pack_into("<i", data, functions + 56 + 20, 0)
        code, out, err = self.run_tool("script", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn("ProgID Scripting.Dictionary\tvtable slot 0", out)

    def test_legacy_packed_ax_with_a_shorter_header(self):
        ax = bytearray(script([("a.dll", ["proc"])]))
        del ax[96:112]
        struct.pack_into("<I", ax, 4, 0x330)
        struct.pack_into("<I", ax, 12, len(ax))
        for field in range(16, 88, 8):
            offset, = struct.unpack_from("<I", ax, field)
            if offset:
                struct.pack_into("<I", ax, field, offset - 16)
        data = program([("start.ax", scramble(ax, 13, 186, -1))])
        code, out, err = self.run_tool("script", self.write(data))
        self.assertEqual(code, 0, err)
        self.assertIn("a.dll\tproc", out.splitlines())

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
    def assert_script_rejected(self, data, message):
        dump = Path(self.folder.name) / "keep.ax"
        dump.write_bytes(b"existing data")
        code, out, err = self.run_tool("script", self.write(data), "--dump", dump)
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn(message, err)
        self.assertEqual(dump.read_bytes(), b"existing data")

    def test_ax_declared_size_is_checked_for_standalone_and_packed_input(self):
        ax = script()
        for data in (ax + b"trailer", ax[:-1], program([("start.ax", ax[:-1])])):
            with self.subTest(length=len(data)):
                self.assert_script_rejected(data, "AX declares")

    def test_sections_and_record_widths_are_checked_before_dump(self):
        ax = (FIXTURES / "3.7-release.ax").read_bytes()
        ds, = struct.unpack_from("<I", ax, 24)
        for field, value, message in (
            (16, 96, "code section starts outside"),
            (24, 108, "DS section overlaps the header"),
            (40, ds, "section overlaps another section"),
            (80, len(ax), "HPIDAT section runs past the end"),
            (20, 3, "CS section has an incomplete record"),
            (36, 5, "OT section has an incomplete record"),
            (52, 63, "LIBDAT section has an incomplete record"),
            (60, 167, "FINFO section has an incomplete record"),
            (68, 23, "MINFO section has an incomplete record"),
            (84, 15, "HPIDAT section has an incomplete record"),
            (108, 3, "EXOPT section has an incomplete record"),
        ):
            with self.subTest(field=field, value=value):
                data = bytearray(ax)
                struct.pack_into("<I", data, field, value)
                self.assert_script_rejected(data, message)

    def test_runtime_name_must_be_contained_in_its_section(self):
        data = bytearray((FIXTURES / "encoding" / "3.6-utf8-runtime-name.ax").read_bytes())
        code, = struct.unpack_from("<I", data, 16)
        struct.pack_into("<I", data, 92, code)
        self.assert_script_rejected(data, "runtime name is outside the runtime options")

    def test_exopt_records_and_terminator_are_validated_before_dump(self):
        ax = (FIXTURES / "metadata" / "3.7" / "review-options.ax").read_bytes()
        opt, size = struct.unpack_from("<II", ax, 104)
        self.assertEqual(opt + size, len(ax))
        options = ax[opt:]
        tag, count = struct.unpack_from("<HH", options)
        self.assertEqual(tag, 1)
        varfix = (1 + count) * 4
        ds_size, = struct.unpack_from("<I", ax, 28)
        variants = (
            (options[:4], "EXOPT record 1 is truncated"),
            (options[:-8], "EXOPT record 2 is truncated"),
            (options[:-4], "EXOPT is missing its terminator"),
            (options + bytes(4), "EXOPT has an invalid terminator"),
            (options[:-4] + struct.pack("<HH", 0, 1), "EXOPT has an invalid terminator"),
            (struct.pack("<HH", 1, 0) + options[4:], "invalid length for tag 1"),
            (struct.pack("<HH", 99, count) + options[4:], "unsupported tag"),
            (options[:4] + struct.pack("<i", ds_size) + options[8:], "EXOPT DSINDEX entry does not point"),
            (options[:varfix] + struct.pack("<HH", 2, 2) + options[varfix + 4:], "invalid length for tag 2"),
            (options[:varfix + 4] + struct.pack("<I", 1) + options[varfix + 8:], "invalid variable index"),
            (options[:varfix + 8] + struct.pack("<I", 6) + options[varfix + 12:], "invalid variable index or type"),
        )
        for extra, message in variants:
            with self.subTest(message=message):
                data = bytearray(ax[:opt] + extra)
                struct.pack_into("<I", data, 12, len(data))
                struct.pack_into("<I", data, 108, len(extra))
                self.assert_script_rejected(data, message)
        data = bytearray(ax)
        struct.pack_into("<i", data, 8, -1)
        self.assert_script_rejected(data, "EXOPT VARFIX has an invalid variable index or type")

    def test_dll_records_and_references_are_validated(self):
        ax = (FIXTURES / "3.7-release.ax").read_bytes()
        ds, ds_size = struct.unpack_from("<II", ax, 24)
        libs, _, functions = struct.unpack_from("<III", ax, 48)
        plugins, = struct.unpack_from("<I", ax, 80)
        tail = ax.index(b"other branch\0", ds) - ds
        cases = (
            ("<i", libs, 2, "LIBDAT record 0 has invalid on-disk type"),
            ("<i", libs, 3, "DLL function 0 refers to an invalid library"),
            ("<i", libs + 4, -2, "DLL library 0 name does not point to a string"),
            ("<h", functions, -1, "DLL function 0 refers to an invalid library"),
            ("<h", functions, 4, "DLL function 0 refers to an invalid library"),
            ("<h", functions, 1, "DLL function 0 refers to an invalid library"),
            ("<h", functions + 2, -4, "DLL function 0 has invalid on-disk type"),
            ("<h", functions + 2, 0, "DLL function 0 has invalid on-disk type"),
            ("<i", functions + 8, 4, "parameter range outside MINFO"),
            ("<i", functions + 12, ds_size, "DLL function 0 name does not point to a string"),
            ("<i", plugins + 8, ds_size, "HPIDAT record 0 function name does not point to a string"),
        )
        for fmt, offset, value, message in cases:
            with self.subTest(offset=offset, value=value):
                data = bytearray(ax)
                struct.pack_into(fmt, data, offset, value)
                self.assert_script_rejected(data, message)
        data = bytearray(ax)
        struct.pack_into("<i", data, functions + 12, tail)
        data[ds + ds_size - 1] = ord("x")
        self.assert_script_rejected(data, "DLL function 0 name points to an unterminated string")

    def test_dll_and_com_strings_cannot_reference_binary_iids(self):
        ax = (FIXTURES / "3.7-release.ax").read_bytes()
        libs, _, functions = struct.unpack_from("<III", ax, 48)
        iid, = struct.unpack_from("<i", ax, libs + 16 + 4)
        for offset in (libs + 4, libs + 16 + 12, functions + 12):
            for string_start in (iid, iid + 4):
                with self.subTest(offset=offset, string_start=string_start):
                    data = bytearray(ax)
                    struct.pack_into("<i", data, offset, string_start)
                    self.assert_script_rejected(data, "overlaps a binary COM IID")

    def test_com_references_outside_their_tables_are_refused(self):
        original = (FIXTURES / "3.7-release.ax").read_bytes()
        ds_size, = struct.unpack_from("<I", original, 28)
        libs, _, functions, _ = struct.unpack_from("<4I", original, 48)
        for fmt, offset, value, message in (
            ("<i", libs + 16 + 4, ds_size - 15, "a COM IID runs past"),
            ("<i", libs + 16 + 12, ds_size, "COM class reference"),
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

    def test_com_declarations_and_vtable_slots_are_validated(self):
        ax = (FIXTURES / "3.7-release.ax").read_bytes()
        functions, _, parameters = struct.unpack_from("<III", ax, 56)
        declaration, method = functions + 28, functions + 56
        for fmt, field, value, message in (
            ("<i", method + 20, -2, "invalid vtable slot"),
            ("<i", method + 20, -1, "invalid vtable slot"),
            ("<i", declaration + 20, 0, "no first COM object parameter"),
            ("<i", method + 12, 0, "must omit its function name"),
            ("<h", parameters + 8, 4, "no first COM object parameter"),
            ("<h", declaration, 2, "multiple declarations"),
        ):
            with self.subTest(field=field, value=value):
                data = bytearray(ax)
                struct.pack_into(fmt, data, field, value)
                self.assert_script_rejected(data, message)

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
