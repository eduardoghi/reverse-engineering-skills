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
import zlib
from collections import Counter
from pathlib import Path

from tools import python_tool

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
TOOL = python_tool("hsp-unpack")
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


def scramble(plain, xor_key, add_key, sign, older=False):
    """Scramble a script as the runtime undoes it, or as the one of HSP up to 3.2 does."""
    out = bytearray()
    previous = 0
    for value in plain:
        difference = (sign * (value - previous)) & 0xFF
        out.append(((difference ^ xor_key) - add_key) & 0xFF if older else ((difference - add_key) & 0xFF) ^ xor_key)
        previous = value
    return bytes(out)


OPTIONS_FIELDS = (0, 9, 17, 20, 23, 26, 29, 32)


def packed_options(offset, archive=b"", key=0):
    """The options of a runtime (optmes) as the tool that packs a program writes them."""
    checksum = (sum(archive) + (key >> 24) // 7 * len(archive)) & 0xFFFF
    options = (bytes(9) + b"%d" % (offset - 0x10000)).ljust(19, b"\0") + b"x\x80\2y\xe0\1d\0\0"
    return options + struct.pack("<cHcI", b"s", checksum, b"k", key)


def runtime_image(fill=b"", options=None, wide=False, fields=OPTIONS_FIELDS, name=b"START.AX", letters=b"HSPHED~~"):
    """A PE whose code names each field of the options, which end the file. Right before them are the letters that they are
    compared with, which the code names unless they are empty, and the name of the script. fill is in the data too."""
    size = 0x10000 + 36
    address = 0x2000 + 0x10000 - 0x400
    code = b""
    for field in (*[-8] * bool(letters), *fields, -24):
        if wide:
            code += b"\x48\x8b\x05" + struct.pack("<i", address + field - (0x1000 + len(code) + 7))
        else:
            code += b"\xa1" + struct.pack("<I", 0x400000 + address + field)
    optional = struct.pack("<H14xI8xII", 0x10b, 0x1000, 0x400000, 0x1000).ljust(0xe0, b"\0")
    if wide:
        optional = struct.pack("<H14xI4xQI", 0x20b, 0x1000, 0x140000000, 0x1000).ljust(0xe0, b"\0")
    sections = struct.pack("<8sIIII12xI", b".text", 0x200, 0x1000, 0x200, 0x200, 0x60000020)
    sections += struct.pack("<8sIIII12xI", b".data", size - 0x400, 0x2000, size - 0x400, 0x400, 0xc0000040)
    header = b"MZ".ljust(60, b"\0") + struct.pack("<I", 64)
    header += b"PE\0\0" + struct.pack("<HH12xHH", 0x8664 if wide else 0x14c, 2, len(optional), 0x102) + optional + sections
    # The sum of the name comes after the code that reads it.
    code += b"\x81\xf9\x85\xd3\xce\x6c"
    image = header.ljust(0x200, b"\0") + code.ljust(0x200, b"\xcc") + fill
    image = image.ljust(0x10000 - 24, b"\0") + bytes(letter - 40 for letter in name).ljust(16, b"\0")
    image += bytes(letter - 48 for letter in letters).ljust(8, b"\0")
    return image + (packed_options(size) if options is None else options)


def hide(plain, table):
    """Scramble a script so that the table of its key gives it back."""
    return bytes(table.index((value - last) & 0xFF) for last, value in zip(b"\0" + plain, plain))


def archive(files, encrypted=(), gap=0, names=0, older=False, stored=()):
    """A DPMX archive. files holds pairs of name and bytes. The names in encrypted get the flag of #epack, and their bytes
    are scrambled for a runtime with 0 for a key, or for one of HSP up to 3.2, unless they are in stored. gap is the number of bytes
    between the table and the files, and names how many of them the header gives to long names. A name that is text is
    stored in CP932."""
    table = bytearray()
    body = bytearray()
    size = gap - names + sum(len(blob) for _, blob in files)
    for name, blob in files:
        raw_name = name if isinstance(name, bytes) else name.encode("cp932")
        flag = int(name in encrypted)
        if flag and name not in stored:
            blob = hide(blob, list(hsp.runtime_tables(0, size, flag))[not older])
        table += raw_name.ljust(16, b"\0") + struct.pack("<iIII", -1, flag, len(body), len(blob))
        body += blob
    return b"DPMX" + struct.pack("<III", 16 + len(table) + gap, len(files), names) + bytes(table) + bytes(gap) + bytes(body)


def pack(image, archive, key=0):
    """A runtime whose options, at its end, take the archive appended to it."""
    return image[:-36] + packed_options(len(image), archive, key) + archive


def program(files, fill=b"", encrypted=()):
    """A runtime with an archive appended."""
    return pack(runtime_image(fill), archive(files, encrypted))


class ToolCase(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)

    def write(self, data):
        path = os.path.join(self.folder.name, "keygen.exe")
        with open(path, "wb") as output:
            output.write(data)
        self.path = path
        return path

    def run_tool(self, *args):
        env = dict(os.environ, PYTHONIOENCODING="utf-8")
        result = subprocess.run([sys.executable, TOOL, *args], capture_output=True, env=env, timeout=60)
        # On Windows the version in Python ends its lines with CRLF.
        return result.returncode, result.stdout.decode("utf-8"), result.stderr.decode("utf-8").replace(os.linesep, "\n")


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
                        self.assertEqual(code, 2)
                        self.assertIn("incomplete, with 1 of 3 files written as stored", err)
                        self.assertEqual((Path(target) / "plain.txt").read_bytes(), plain_file)
                        self.assertEqual((Path(target) / "start.ax").read_bytes(), ax)
                        stored = (Path(target) / "private.txt.encrypted").read_bytes()
                        self.assertEqual(len(stored), len(private_file))
                        self.assertNotEqual(stored, private_file)

    def test_key_of_the_options_decodes_the_files_of_the_runtime(self):
        plain = {"private.txt": (FIXTURES / "src" / "private.txt").read_bytes()}
        for version in ("3.51", "3.6"):
            data = lzma.decompress((FIXTURES / f"{version}-trimmed.xz").read_bytes())
            start = self.manifest["releases"][version]["executable_layout"]["overlay_offset"]
            options = data.index(b"%5d" % (start - 0x10000)) - 9
            key, = struct.unpack_from("<I", data, options + 32)
            plain["start.ax"] = (FIXTURES / self.manifest["releases"][version]["packed_script"]).read_bytes()
            for index, name in enumerate(("plain.txt", "private.txt", "start.ax")):
                flag, offset, size = struct.unpack_from("<III", data, start + 16 + 32 * index + 20)
                stored = data[start + 112 + offset:start + 112 + offset + size]
                if name in plain:
                    with self.subTest(version=version, name=name):
                        _, table = hsp.runtime_tables(key, len(data) - start - 112, flag)
                        self.assertEqual(hsp.unscramble(stored, table), plain[name])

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
        self.assertIn("[String literals]\nnormal string", out.replace("\r\n", "\n"))
        self.assertNotIn("ABCDEFGH", out)

    def test_encoding_option_also_applies_to_packed_ax(self):
        data = (FIXTURES / "encoding" / "3.6-utf8-unmarked.ax").read_bytes()
        packed = program([("start.ax", data)], encrypted=["start.ax"])
        code, out, err = self.run_tool("script", self.write(packed), "--encoding", "utf-8")
        self.assertEqual(code, 0, err)
        self.assertIn("日本語のサンプル", out.splitlines())


class Decoding(unittest.TestCase):
    def test_every_kind_of_key_comes_back(self):
        plain = script([("USER32.DLL", ["GetParent"])], ["hello there"])
        for xor_key, add_key, sign, older in ((13, 186, -1, False), (11, 160, -1, False), (114, 199, 1, False),
                                              (0, 0, 1, False), (255, 255, -1, False), (13, 186, 1, True),
                                              (114, 199, 1, True)):
            with self.subTest(xor_key=xor_key, add_key=add_key, sign=sign, older=older):
                self.assertEqual(hsp.decode_script(scramble(plain, xor_key, add_key, sign, older)), plain)

    def test_plain_script_is_returned_as_is(self):
        plain = script()
        self.assertEqual(hsp.decode_script(plain), plain)

    def test_wrong_size_in_the_header_is_refused(self):
        plain = bytearray(script())
        struct.pack_into("<I", plain, 12, 1)
        with self.assertRaisesRegex(hsp.HspError, "doesn't decode"):
            hsp.decode_script(scramble(bytes(plain), 13, 186, -1))

    def test_script_that_two_keys_decode_is_refused(self):
        plain = bytearray(script(strings=["Baaaacab"]))
        struct.pack_into("<I", plain, 8, 2)
        stored = scramble(bytes(plain), 7, 1, 1, older=True)
        self.assertEqual(sum(hsp.unscramble(stored, table) == plain for table in set(hsp.script_tables(stored))), 1)
        with self.assertRaisesRegex(hsp.HspError, "more than one script"):
            hsp.decode_script(stored)

    def test_key_of_the_runtime_is_made_as_its_code_does(self):
        # The first is of a program that comes with HSP 3.1. A runtime without options has the key of the last one.
        for key, size, flag, older, xor_key, last in ((0x67bd8143, 2351791, 0x7bf0a806, True, 125, 141),
                                                      (0xe97d2555, 99186, 0x1f1a0933, False, 62, 21),
                                                      (0xffffffff, 99186, 0x00000001, True, 0, 0xff),
                                                      (0xffffffff, 99186, 0x00000001, False, 0x05, 0xfa)):
            with self.subTest(key=key, older=older):
                table = list(hsp.runtime_tables(key, size, flag))[not older]
                expected = (bytes((value - last & 0xff) ^ xor_key for value in range(256)) if older
                            else bytes((value ^ xor_key) - last & 0xff for value in range(256)))
                self.assertEqual(table, expected)

    def test_data_that_isnt_a_script_is_refused(self):
        with self.assertRaisesRegex(hsp.HspError, "doesn't decode"):
            hsp.decode_script(bytes(range(200)))

    def test_short_script_is_refused(self):
        with self.assertRaisesRegex(hsp.HspError, "too short"):
            hsp.decode_script(b"\x01\x02")


class Commands(ToolCase):
    def test_version_says_which_one_runs(self):
        code, out, err = self.run_tool("--version")
        self.assertEqual((code, err), (0, ""))
        self.assertRegex(out.replace("\r\n", "\n"), r"\Ahsp-unpack (\(Python\)|[0-9.]+ \(Rust\))\n\Z")

    def sample(self):
        plain = script([("BASSMOD.dll", ["BASSMOD_Init", "BASSMOD_Free"]), ("R2RJUCE.dll", ["GetMD5A"])], ["Input your name", "Generate"])
        return program([("bg.bmp", b"BM" + bytes(50)), ("start.ax", plain)], encrypted=["start.ax"]), plain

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
        self.assertEqual(out.splitlines()[:2], ["[Imports]", ""])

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
        data = program([("start.ax", ax)], encrypted=["start.ax"])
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
        self.assertEqual((code, err), (0, ""))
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
        code, out, err = self.run_tool("script", self.write(program([("start.ax", plain)], encrypted=["start.ax"])))
        self.assertEqual(code, 0, err)
        section = out.replace("\r\n", "\n").split("\n\n")[0].split("\n")
        self.assertEqual(section, ["[Imports]", "kernel32.dll\tSleep", "evilplugin.dll\t#regcmd _hsp3hpi_init@4 (loaded at start)",
                                   "ab\t#regcmd f (loaded at start)"])

    def test_control_characters_are_escaped(self):
        plain = script(strings=["red\x1b[31m"])
        code, out, err = self.run_tool("script", self.write(program([("start.ax", plain)])))
        self.assertEqual(code, 0, err)
        self.assertNotIn("\x1b", out)
        self.assertIn("\\u001b[31m", out)
        # A line break in a name would look like one more file in the list.
        code, out, err = self.run_tool("list", self.write(program([("a\r\n9\tb", b"x"), ("start.ax", plain)])))
        self.assertEqual((code, out.splitlines()[0]), (0, "1\ta\\u000d\\u000a9\\u0009b"), err)
        # Or like one more line of what extract tells about each file, or of a refusal.
        path = self.write(program([("a\r\nb", b"x"), ("c\r\nd.ax", b"text"), ("start.ax", plain)]))
        code, out, err = self.run_tool("extract", path, os.path.join(self.folder.name, "out"))
        self.assertEqual((code, out.splitlines()[1:]), (2, [
            "c\\u000d\\u000ad.ax doesn't decode to an HSP3 script and was written as stored, as c__d.ax.scrambled",
            "a\\u000d\\u000ab was written as a__b",
        ]), err)
        code, _, err = self.run_tool("list", self.write(archive([("a\r\nb", b"text")])[:-1]))
        self.assertEqual((code, len(err.splitlines())), (2, 1), err)
        self.assertIn("b runs past the end of the file", err)


def chunk(kind, data, order="<"):
    return kind + struct.pack(f"{order}I", len(data)) + data + bytes(len(data) % 2 if order == "<" else 0)


def png_chunk(kind, data):
    return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data))


def ogg_page(number, data):
    sizes = bytes([255] * (len(data) // 255) + [len(data) % 255])
    page = b"OggS\0\0" + struct.pack("<QIIIB", number, 7, number, 0, len(sizes)) + sizes + data
    total = 0
    for byte in page:
        total ^= byte << 24
        for _ in range(8):
            total = total << 1 & 0xFFFFFFFF ^ (0x04C11DB7 if total >> 31 else 0)
    return page[:22] + struct.pack("<I", total) + page[26:]


NOISE = bytes(value * value % 251 for value in range(600))


def riff(data=NOISE, fields=(1, 2, 8000, 32000, 4, 16)):
    body = b"WAVE" + chunk(b"fmt ", struct.pack("<HHIIHH", *fields)) + chunk(b"data", data)
    return chunk(b"RIFF", body)


def bmp(width=5, height=-3, depth=24, data=bytes(range(48)), packing=0):
    size = struct.pack("<I", len(data)) if packing else bytes(4)
    header = struct.pack("<IiiHHI", 40, width, height, 1, depth, packing) + size + bytes(16)
    return b"BM" + struct.pack("<III", 54 + len(data), 0, 54) + header + data


def icon(width=16, height=16):
    images = [struct.pack("<IIIHH", 40, width, 2 * height, 1, 4) + NOISE[:100], PNG]
    start, table = 6 + 16 * len(images), b""
    for image in images:
        table += struct.pack("<BBBBHHII", 16, 16, 0, 0, 1, 4, len(image), start)
        start += len(image)
    return b"\0\0\1\0" + struct.pack("<H", len(images)) + table + b"".join(images)


PNG = b"\x89PNG\r\n\x1a\n" + png_chunk(b"IHDR", bytes(13)) + png_chunk(b"IDAT", NOISE) + png_chunk(b"IEND", b"")
GIF = (b"GIF89a" + struct.pack("<HHBBB", 4, 4, 0x80, 0, 0) + bytes(6) + b"!\xf9\4\0\0\0\0\0"
       + b"," + struct.pack("<HHHHB", 0, 0, 4, 4, 0) + b"\2\3abc\0;")
JPEG = (b"\xff\xd8" + b"\xff\xe0\0\x07JFIF\0" + b"\xff\xc0\0\5\1\2\3" + b"\xff\xda\0\4\1\2" + b"image\xff\0\xff\xd0more\xff\xff\xd9")
OGG = ogg_page(0, NOISE) + ogg_page(1, b"end")
MIDI = b"MThd" + struct.pack(">IHHH", 6, 1, 2, 96) + 2 * chunk(b"MTrk", b"\0\x90\x40\x40\0\xff\x2f\0", ">")
# A text proves its key only when it has enough different bytes, which one line repeated doesn't.
TEXT = ("The quick brown fox jumps over 13 lazy dogs.\r\n[Window]\r\nWidth=640; Path=\"C:\\Data\"\r\n"
        "全体の流れを確認して、次の画面へ進む。\r\n").encode("cp932")
FORMATS = {
    "a.png": PNG, "a.gif": GIF, "a.jpg": JPEG, "a.bmp": bmp(), "packed.bmp": bmp(packing=1), "a.wav": riff(),
    "tagged.wav": riff() + chunk(b"LIST", b"INFO"), "a.ogg": OGG, "a.mid": MIDI, "a.ico": icon(), "a.txt": TEXT,
    "utf8.txt": TEXT.decode("cp932").encode(), "long.txt": TEXT * 40, "empty.txt": b"",
}


def changed(data, at, value):
    return data[:at] + value + data[at + len(value):]


# Files that start as a format does and don't follow it to the end, with what a rule that looks at less would take.
DAMAGED = {
    "cut.png": PNG[:-1], "byte.png": changed(PNG, 80, b"\xee"), "more.png": PNG + b"\0", "rest.png": PNG[:33] + NOISE,
    "huge.png": changed(PNG, 33, b"\xff\xff\xff\xff"), "order.png": PNG[:8] + PNG[33:],
    "cut.gif": GIF[:-1], "more.gif": GIF + b"\0", "empty.gif": GIF[:19] + b";", "block.gif": GIF[:19] + b"?" + GIF[20:],
    "cut.jpg": JPEG[:-1], "more.jpg": JPEG + b"\0", "marker.jpg": JPEG.replace(b"\xff\xd0", b"\xff\xc0"),
    "frame.jpg": JPEG.replace(b"\xff\xc0", b"\xff\xc4"), "none.jpg": b"\xff\xd8\xff\xd9",
    "segment.jpg": JPEG[:2] + b"\xff\2\0\2" + JPEG[2:],
    "size.bmp": bmp() + bytes(4), "width.bmp": bmp(width=6), "wide.bmp": bmp(width=-0x80000000, height=0x7fffffff),
    "over.bmp": bmp(width=-0x80000000, height=-0x80000000, depth=32),
    "empty.bmp": bmp(width=-0x80000000, height=-0x80000000, depth=32, data=b""),
    "depth.bmp": bmp(depth=23), "side.bmp": bmp(height=1),
    "size.wav": changed(riff(), 4, struct.pack("<I", 100)), "cut.wav": riff()[:-1], "over.wav": changed(riff(), 4, b"\xff\xff\xff\xff"),
    "rate.wav": riff(fields=(1, 2, 8000, 32001, 4, 16)), "frame.wav": riff(fields=(1, 2, 8000, 24000, 3, 16)),
    "name.wav": riff().replace(b"data", b"d\1ta"), "tail.wav": riff() + b"LIST", "zero.wav": b"RIFF\4\0\0\0WAVE",
    "byte.ogg": changed(OGG, 90, b"\xee"), "cut.ogg": OGG[:-1], "end.mid": MIDI[:-1] + b"\1", "more.mid": MIDI + b"\0",
    "size.mid": changed(MIDI, 18, b"\0\0\0\2"), "tracks.mid": changed(MIDI, 10, b"\0\0"),
    "width.ico": icon(width=17), "height.ico": icon(height=8), "place.ico": changed(icon(), 18, b"\x27"), "more.ico": icon() + b"\0",
    "none.ico": b"\0\0\1\0\0\0", "short.txt": TEXT[:20],
    "control.txt": TEXT + b"\1", "open.txt": TEXT + b"\x81", "table.dat": struct.pack("<20I", *range(20)), "one.txt": b"a",
    # Another key gives a text of 4096 bytes from one with few different bytes.
    "map.txt": b"0001000\r\n0001000\r\n0000333\r\n" * 200,
}


class EncryptedFiles(ToolCase):
    """A file encrypted with #epack counts as decoded only when its own format proves the key."""

    def extract(self, data, *options):
        target = Path(tempfile.mkdtemp(dir=self.folder.name))
        code, out, err = self.run_tool("extract", self.write(data), target, *options)
        return code, out.splitlines(), err, {path.name: path.read_bytes() for path in target.iterdir()}

    def test_file_that_proves_its_key_is_decoded(self):
        # The script tells whether the runtime is of HSP up to 3.2.
        for older in (True, False):
            files = dict(FORMATS, **{"start.ax": script(), "plain.dat": b"not marked"})
            data = pack(runtime_image(), archive(files.items(), [*FORMATS, "start.ax"], older=older))
            with self.subTest(older=older):
                code, out, err, written = self.extract(data)
                self.assertEqual((code, err), (0, ""))
                self.assertEqual(written, files)
                self.assertEqual(out[1:], [f"{len(FORMATS) - 1} of them were encrypted with #epack, and their formats prove that "
                                           "they decoded"])

    def test_file_that_proves_nothing_is_kept_as_stored(self):
        packed = archive([*DAMAGED.items(), ("a.png", PNG), ("start.ax", script())], [*DAMAGED, "a.png", "start.ax"])
        code, out, err, written = self.extract(pack(runtime_image(), packed))
        self.assertEqual(code, 2)
        self.assertIn(f"incomplete, with {len(DAMAGED)} of {len(DAMAGED) + 2} files written as stored\n", err)
        self.assertEqual(err.count("\n"), 1)
        self.assertEqual(len(written), 2 * len(DAMAGED) + 2)
        self.assertEqual(out[1], "1 of them were encrypted with #epack, and their formats prove that they decoded")
        for index, (name, plain) in enumerate(DAMAGED.items()):
            with self.subTest(name=name):
                offset, size = struct.unpack_from("<II", packed, 16 + 32 * index + 24)
                start = 16 + 32 * (len(DAMAGED) + 2) + offset
                self.assertEqual(written[f"{name}.encrypted"], packed[start:start + size])
                self.assertEqual(written[f"{name}.unconfirmed"], plain)
                self.assertEqual(out[2 + index], f"{name} is encrypted with #epack and was written as stored, as {name}.encrypted. "
                                 f"{name}.unconfirmed has what decoding it gives, which isn't confirmed")

    def test_texts_over_the_limit_are_not_tried(self):
        # Another key gives a text from a short one, which is soon found.
        files = [(f"{number}", b"text") for number in range(1023)]
        files += [("last.txt", TEXT), ("over.txt", TEXT), ("a.png", PNG)]
        packed = archive([*files, ("start.ax", script())], [*(name for name, _ in files), "start.ax"])
        code, _, _, written = self.extract(pack(runtime_image(), packed))
        self.assertEqual((code, written["last.txt"], written["a.png"]), (2, TEXT, PNG))
        self.assertEqual((written["over.txt.unconfirmed"], "over.txt" in written), (TEXT, False))

    def test_keys_over_the_limit_are_not_tried(self):
        # Many wrong keys read a run of one character as a text, and only the end tells them apart. Some of them read the
        # whole second text, so what it takes depends on the order of the keys.
        texts = [b" " * 62 + TEXT, b" " * (40 + len(TEXT)) + TEXT[:22]]
        names = [f"{number}.txt" for number in range(80)]
        files = [*((name, texts[number % 2]) for number, name in enumerate(names)), ("last.txt", TEXT), ("a.png", PNG),
                 ("start.ax", script())]
        table = list(hsp.runtime_tables(0, sum(len(blob) for _, blob in files), 1))[1]
        taken = []
        for text in texts:
            tried = Counter()
            hsp.is_only_text(hide(text, table), table, tried)
            taken.append(tried["key"])
        self.assertEqual(taken, [1708, 834])
        for room, is_proven in ((taken[0], True), (taken[0] - 1, False)):
            self.assertEqual(hsp.is_only_text(hide(texts[0], table), table, Counter(key=65536 - room)), is_proven)
        code, _, err, written = self.extract(pack(runtime_image(), archive(files, [name for name, _ in files])))
        # Twenty-five of each and one more of the first take 65,258 keys.
        proven = names[:51:2]
        self.assertEqual(code, 2)
        self.assertEqual({name.removesuffix(".unconfirmed") for name in written if name.endswith(".unconfirmed")},
                         {*names, "last.txt"} - {*proven})
        self.assertIn(f"with {81 - len(proven)} of 83 files written as stored\n", err)
        self.assertEqual(written["a.png"], PNG)

    def test_every_key_is_tried_on_a_text(self):
        table = hsp.key_table(48, 34, True)
        # Each one has a byte at an end of what is tried.
        for key in ((0, 50, False), (0x7F, 50, False), (50, 0, True), (50, 0x7F, True)):
            other = hsp.key_table(*key)
            # A key that fails after a while gives no text.
            for limit in (400, 300):
                stored, total, reading = bytearray(), 0, 0
                while len(stored) < 400:
                    fits = [value for value in range(256) if 0x20 <= total + table[value] & 0xFF < 0x7F
                            and (len(stored) >= limit or 0x20 <= reading + other[value] & 0xFF < 0x7F)]
                    stored.append(fits[len(stored) * 7 % len(fits)])
                    total, reading = total + table[stored[-1]] & 0xFF, reading + other[stored[-1]] & 0xFF
                with self.subTest(key=key, limit=limit):
                    self.assertEqual(hsp.is_only_text(bytes(stored), table, Counter()), limit < 400)

    def test_key_that_differs_only_after_the_part_that_is_tried_is_another(self):
        size = 4200 + len(script())
        table = list(hsp.runtime_tables(0, size, 1))[1]
        # Another key that reads half of the bytes alike.
        other = next(other for other in (hsp.key_table(xor, last, False) for xor in range(128) for last in range(256))
                     if sum(map(int.__eq__, table, other)) == 128)
        alike = [value for value in range(256) if table[value] == other[value]]
        stored, total = bytearray(), 0
        for index in range(4200):
            fits = [value for value in (alike if index < 4100 else range(256)) if 0x20 <= total + table[value] & 0xFF < 0x7F]
            stored.append(fits[index * 7 % len(fits)])
            total = total + table[stored[-1]] & 0xFF
        packed = archive([("a.txt", bytes(stored)), ("start.ax", script())], ["a.txt", "start.ax"], stored=["a.txt"])
        _, _, _, written = self.extract(pack(runtime_image(), packed))
        self.assertIn("a.txt.unconfirmed", written)

    def test_mark_on_a_file_that_is_not_encrypted_proves_nothing(self):
        # The runtime decodes it anyway, so the program doesn't get this image.
        data = pack(runtime_image(), archive([("a.png", PNG), ("start.ax", script())], ["a.png"], stored=["a.png"]))
        code, _, _, written = self.extract(data)
        self.assertEqual((code, written["a.png.encrypted"]), (2, PNG))
        self.assertNotIn("a.png", written)

    def test_file_without_a_known_key_has_no_guess(self):
        packed = archive([("a.dat", NOISE), ("a.png", PNG), ("start.ax", script())], ["a.dat", "a.png"])
        # The script isn't marked, so it doesn't tell which of the two keys is right. The image can be what the other one gives.
        code, out, _, written = self.extract(pack(runtime_image(), packed))
        self.assertEqual((code, sorted(written)), (2, ["a.dat.encrypted", "a.png.encrypted", "start.ax"]))
        self.assertEqual(out[1], "a.dat is encrypted with #epack and was written as stored, as a.dat.encrypted")
        # Nor does an archive that the options don't point to, or one without a runtime.
        image = runtime_image()
        for data, options in ((packed, ()), (pack(image, packed) + packed, [f"--archive={len(image) + len(packed)}"])):
            code, _, _, written = self.extract(data, *options)
            self.assertEqual((code, sorted(written)), (2, ["a.dat.encrypted", "a.png.encrypted", "start.ax"]))

    def test_key_of_the_chosen_archive_is_the_one_of_the_options(self):
        packed = archive([("a.png", PNG), ("start.ax", script())], ["a.png", "start.ax"])
        code, _, err, written = self.extract(pack(runtime_image(), packed), f"--archive={len(runtime_image())}")
        self.assertEqual((code, err, written["a.png"]), (0, "", PNG))

    def test_names_of_encrypted_files_are_never_taken_twice(self):
        files = [("x.encrypted", b"plain"), ("x", b"first"), ("X", b"second"), ("x.unconfirmed", b"plain"), ("start.ax", script())]
        code, out, err, written = self.extract(pack(runtime_image(), archive(files, ["x", "X", "start.ax"])))
        self.assertEqual(code, 2)
        self.assertEqual(sorted(written), ["X.encrypted~3", "X.unconfirmed~2", "start.ax", "x.encrypted", "x.encrypted~2",
                                           "x.unconfirmed", "x.unconfirmed~3"])
        self.assertEqual((written["x.unconfirmed"], written["X.unconfirmed~2"]), (b"first", b"second"))
        self.assertIn("X is encrypted with #epack and was written as stored, as X.encrypted~3. X.unconfirmed~2 has", out[2])

    def test_no_key_makes_both_runtimes_read_a_script(self):
        # So a marked start.ax always tells the generation. What separates the keys of the two depends only on the flag.
        def steps(first, second):
            return {((value + second & 0xFF) ^ flag) - ((value + first & 0xFF) ^ flag) & 0xFF
                    for value in range(256) for flag in range(256)}
        differences = [value - last & 0xFF for last, value in zip(b"\0HSP", b"HSP3")]
        subtractions = steps(0xAA, 0xA5)
        for step in steps(0x55, 0x5A):
            for xor in range(256):
                stored = [value ^ xor for value in differences]
                for last in range(256):
                    # The subtraction of the later runtime that reads the first byte has to read the others too.
                    hidden = [value + last & 0xFF for value in stored]
                    later = {(value ^ (xor + step & 0xFF)) - plain & 0xFF for value, plain in zip(hidden, differences)}
                    self.assertFalse(len(later) == 1 and later.pop() - last & 0xFF in subtractions)


class RuntimeOptions(ToolCase):
    """The runtime opens the archive that its options name, so a report on any other one describes what doesn't run."""

    def setUp(self):
        super().setUp()
        self.archive = archive([("start.ax", script(strings=["the archive"]))])

    def assert_refused(self, data, message):
        path = self.write(data)
        for command in (["list", path], ["script", path], ["disasm", path], ["extract", path, self.folder.name]):
            with self.subTest(command=command[0]):
                code, out, err = self.run_tool(*command)
                self.assertEqual((code, out), (2, ""), err)
                self.assertIn(message, err)

    def test_options_that_the_code_reads_are_followed(self):
        for wide in (False, True):
            with self.subTest(wide=wide):
                code, out, err = self.run_tool("script", self.write(pack(runtime_image(wide=wide), self.archive)))
                self.assertEqual(code, 0, err)
                self.assertIn("the archive", out)

    def test_archive_of_an_older_runtime_is_checked_too(self):
        older = archive([("start.ax", script(strings=["the archive"]))], encrypted=["start.ax"], older=True)
        whole = pack(runtime_image(), older)
        code, out, err = self.run_tool("script", self.write(whole))
        self.assertEqual(code, 0, err)
        self.assertIn("the archive", out)
        self.assert_refused(whole + b"\1", "doesn't add up to the checksum")

    def test_key_of_the_options_tells_which_of_two_scripts_starts(self):
        # Ordinary programs have a script that two keys decode too.
        plain = script(strings=["the one that runs"])
        for older, gap, names, key in ((True, 0, 0, 0xf487a359), (True, 3, 0, 0xdc0ba98a),
                                       (False, 3, 3, 0xa93e9cfd), (False, 3, 0, 0x8b64ebcd)):
            with self.subTest(older=older, gap=gap, names=names):
                table = list(hsp.runtime_tables(key, len(plain) + gap - names, 1))[not older]
                stored = hide(plain, table)
                with self.assertRaisesRegex(hsp.HspError, "more than one script"):
                    hsp.decode_script(stored)
                whole = pack(runtime_image(), archive([("start.ax", stored)], ["start.ax"], gap, names, stored=["start.ax"]), key)
                path = self.write(whole)
                target = os.path.join(self.folder.name, f"out-{older}-{gap}-{names}")
                for args in (("script", path), ("script", path, f"--archive={len(runtime_image())}"),
                             ("extract", path, target)):
                    code, out, err = self.run_tool(*args)
                    self.assertEqual(code, 0, err)
                with open(os.path.join(target, "start.ax"), "rb") as source:
                    self.assertEqual(source.read(), plain)
        # The options of a runtime say nothing about an archive that it doesn't open.
        both = whole + archive([("start.ax", stored)], ["start.ax"], gap, stored=["start.ax"])
        code, _, err = self.run_tool("script", self.write(both), f"--archive={len(whole)}")
        self.assertEqual(code, 2)
        self.assertIn("more than one script", err)

    def test_script_that_the_runtime_cannot_read_is_refused(self):
        plain = script(strings=["never runs"])
        scrambled = scramble(plain, 13, 186, -1)
        marked = bytearray(archive([("start.ax", plain)]))
        marked[36] = 1
        for name, files in (("another key", archive([("start.ax", scrambled)], ["start.ax"], stored=["start.ax"])),
                            ("scrambled without the flag", archive([("start.ax", scrambled)])),
                            ("plain with the flag", bytes(marked))):
            with self.subTest(name=name):
                whole = pack(runtime_image(), files)
                self.assert_refused(whole, "start.ax in the archive at 0x10024 doesn't give the runtime a script of the size that it declares")
                code, out, err = self.run_tool("script", self.write(whole), "--archive=0x10024")
                self.assertEqual(code, 0, err)
                self.assertIn("never runs", out)
                self.assertIn("doesn't give the runtime a script of the size", err)
        self.assert_refused(pack(runtime_image(), archive([("start.ax", plain + b"\0")])), "this can't tell what the program runs")

    def test_archive_that_does_not_add_up_is_refused(self):
        key = 0xFFEEDDCC
        whole = pack(runtime_image(), self.archive, key)
        code, _, err = self.run_tool("list", self.write(whole))
        self.assertEqual(code, 0, err)
        size = len(runtime_image())
        # A byte after the archive counts too, and so does the seed that comes from the key.
        for data in (whole + b"\1", whole[:-1], runtime_image(options=packed_options(size, self.archive)[:-4]
                                                               + struct.pack("<I", key)) + self.archive):
            self.assert_refused(data, f"the archive at {size:#x} doesn't add up to the checksum")
        code, _, err = self.run_tool("list", self.write(whole + b"\1"), f"--archive={size}")
        self.assertEqual(code, 0, err)
        self.assertIn(f"the archive at {size:#x} doesn't add up to the checksum in the options of the runtime", err)
        self.assertNotIn("--archive", err)

    def test_chosen_archive_that_the_program_opens_has_no_warning(self):
        size = len(runtime_image())
        path = self.write(pack(runtime_image(), self.archive))
        for command in ("list", "script"):
            code, _, err = self.run_tool(command, path, f"--archive={size}")
            self.assertEqual((code, err), (0, ""))
        for image, doubt in ((runtime_image(options=packed_options(0x20000)), "the options of the runtime don't point to"),
                             (runtime_image(name=b"OTHER.AX"), "the runtime was compressed or changed")):
            for command in ("list", "script"):
                with self.subTest(command=command, doubt=doubt):
                    code, _, err = self.run_tool(command, self.write(image + self.archive), f"--archive={size}")
                    self.assertEqual((code, err.count("\n")), (0, 1))
                    self.assertIn(doubt, err)

    def test_fewer_fields_are_read_by_the_console_runtime(self):
        image = runtime_image(fields=(0, 9, 29, 32))
        code, _, err = self.run_tool("list", self.write(pack(image, self.archive)))
        self.assertEqual(code, 0, err)

    def test_options_that_the_code_does_not_read_are_a_decoy(self):
        # With a letter of the unpacked options in place, the runtime opens a file beside it.
        size = len(runtime_image())
        opens_another = b"H" + packed_options(size)[1:]
        for wide in (False, True):
            image = runtime_image(packed_options(size), opens_another, wide)
            with self.subTest(wide=wide):
                self.assert_refused(image + self.archive, "options of the runtime don't point to the archive")
                self.assert_refused(image + self.archive + packed_options(size),
                                    "options of the runtime don't point to the archive")

    def test_offset_of_a_section_is_rounded_as_the_loader_does(self):
        size = len(runtime_image())
        image = bytearray(runtime_image(options=b"H" + packed_options(size)[1:]) + bytes(0x100))
        image[-36:] = packed_options(size)
        raw = image.index(b".data") + 20
        struct.pack_into("<I", image, raw, 0x500)
        self.assert_refused(image + self.archive, "options of the runtime don't point to the archive")

    def test_number_that_runs_past_the_options_is_not_taken(self):
        # The runtime reads the digits after the options too, so it opens another offset. The checksum, which is made of
        # digits here, is met with bytes after the archive.
        size = len(runtime_image())
        options = bytes(9) + (b"%d" % (size - 0x10000)).rjust(27, b"0")
        checksum, key = struct.unpack_from("<HxI", options, 29)
        tail = bytearray(self.archive + bytes(2000))
        missing = (checksum - sum(tail) - (key >> 24) // 7 * len(tail)) & 0xFFFF
        for index in range(len(self.archive), len(tail)):
            tail[index] = min(missing, 255)
            missing -= tail[index]
        self.assertEqual(missing, 0)
        self.assert_refused(runtime_image(options=options) + tail, "options of the runtime don't point to the archive")

    def test_archive_whose_offsets_wrap_is_found(self):
        # The runtime adds the offsets in 32 bits, so this one starts, and the plain one before it is a decoy.
        wrapped = bytearray(self.archive)
        for at in (4, 40):
            struct.pack_into("<I", wrapped, at, struct.unpack_from("<I", wrapped, at)[0] + 0x80000000)
        image = runtime_image() + archive([("readme.txt", b"text")])
        self.assert_refused(image[:0x10000] + packed_options(len(image), wrapped) + image[0x10024:] + wrapped,
                            "start.ax runs past the end of the file")

    def test_runtime_that_does_not_show_its_options(self):
        path = self.write(runtime_image(fields=()) + self.archive)
        code, _, err = self.run_tool("list", path)
        self.assertEqual(code, 2)
        self.assertIn("compressed or changed", err)
        code, _, err = self.run_tool("list", path, "--archive", hex(len(runtime_image())))
        self.assertEqual(code, 0, err)

    def test_runtime_that_starts_another_script_is_refused(self):
        # The runtime takes TCART.AX too, since it adds up to the same sum as START.AX. Its code names other places before
        # it names the script, and one of them can hold START.AX.
        files = archive([("start.ax", script(strings=["shown"])), ("tcart.ax", script(strings=["started"]))])
        name = bytes(letter - 40 for letter in b"START.AX") + b"\0"
        for wide in (False, True):
            for fields in (OPTIONS_FIELDS, (*OPTIONS_FIELDS, 0x400 - 0x10000)):
                with self.subTest(wide=wide, fields=len(fields)):
                    image = runtime_image(name, wide=wide, fields=fields, name=b"TCART.AX")
                    self.assert_refused(pack(image, files), "compressed or changed")

    def test_code_that_only_looks_like_an_address_does_not_hide_the_name(self):
        # Four bytes between the use of the name and its sum can fall in a section that was added for them.
        files = archive([("start.ax", script(strings=["shown"])), ("tcart.ax", script(strings=["started"]))])
        name = bytes(letter - 40 for letter in b"START.AX")
        image = bytearray(runtime_image(name.ljust(0x200, b"\0"), name=b"TCART.AX"))
        at = image.index(b"\x81\xf9\x85\xd3\xce\x6c")
        image[at:at + 10] = b"\0\0\x44\0" + image[at:at + 6]
        struct.pack_into("<H", image, 70, 3)
        struct.pack_into("<8sIIII12xI", image, 64 + 24 + 0xe0 + 80, b".more", 0x200, 0x40000, 0x200, 0x400, 0xc0000040)
        self.assert_refused(pack(image, files), "compressed or changed")

    def test_options_that_do_not_begin_with_zeros_are_refused(self):
        # The loader can write a zero over the letters that the runtime compares, as the index of a TLS directory, and then
        # a zero that is written here as 0 in ASCII matches it.
        size = len(runtime_image())
        self.assert_refused(runtime_image(options=b"0" + packed_options(size, self.archive)[1:]) + self.archive,
                            "options of the runtime don't point to the archive")

    def test_letters_compared_with_the_options_are_checked(self):
        # With any of them changed, the runtime takes its program for one with no archive and opens a start.ax beside it.
        self.assert_refused(pack(runtime_image(letters=b"0SPHED~~"), self.archive), "compressed or changed")
        # Some compilers put them in the code.
        code, _, err = self.run_tool("script", self.write(pack(runtime_image(letters=b""), self.archive)))
        self.assertEqual(code, 0, err)

    def test_code_that_never_runs_proves_nothing(self):
        # A second section with code can name whatever makes the data look right.
        code = b"\xa1" + struct.pack("<I", 0x402000) + b"\x81\xf9\x85\xd3\xce\x6c"
        image = bytearray(runtime_image(bytes(letter - 40 for letter in b"START.AX").ljust(0x200, b"\0") + code, name=b"TCART.AX"))
        struct.pack_into("<H", image, 70, 3)
        struct.pack_into("<8sIIII12xI", image, 64 + 24 + 0xe0 + 80, b".more", 0x200, 0x20000, 0x200, 0x600, 0x60000020)
        self.assert_refused(pack(image, self.archive), "compressed or changed")
        # The code of the runtime doesn't run either when the program starts somewhere else.
        image = bytearray(runtime_image())
        struct.pack_into("<I", image, 64 + 40, 0x2000)
        self.assert_refused(pack(image, self.archive), "compressed or changed")

    def test_the_id_in_the_code_of_the_runtime_is_not_an_archive(self):
        # hsp3dish of HSP 3.32 to 3.51 has it in line with the entries of the archive, and the text after it reads as a
        # table that reaches them.
        image = runtime_image(bytes(4) + b"DPMXmousdocument")
        self.assertEqual((len(image) - image.index(b"DPMX")) % 32, 0)
        code, out, err = self.run_tool("script", self.write(pack(image, self.archive)))
        self.assertEqual(code, 0, err)
        self.assertIn("the archive", out)

    def test_more_than_one_archive_is_refused_and_each_can_be_read(self):
        other = archive([("start.ax", script(strings=["another one"]))])
        first = len(runtime_image())
        second = first + len(self.archive)
        self.assert_refused(runtime_image() + self.archive + other, f"at {first:#x}, {second:#x}")
        for offset, text in ((hex(first), "the archive"), (str(second), "another one")):
            with self.subTest(offset=offset):
                code, out, err = self.run_tool("script", self.path, f"--archive={offset}")
                self.assertEqual(code, 0, err)
                self.assertIn(text, out)
        code, _, err = self.run_tool("list", self.path, "--archive=8")
        self.assertEqual(code, 2)
        self.assertIn("no DPMX archive at 0x8", err)


class Extraction(ToolCase):
    def test_ax_that_does_not_decode_is_kept_as_stored(self):
        broken = b"\1\2\3\4" * 40
        data = program([("old.ax", broken), ("start.ax", script()), ("after.txt", b"text")])
        target = Path(self.folder.name) / "out"
        code, out, err = self.run_tool("extract", self.write(data), target)
        self.assertEqual(code, 2)
        self.assertIn("incomplete, with 1 of 3 files written as stored", err)
        self.assertEqual(sorted(os.listdir(target)), ["after.txt", "old.ax.scrambled", "start.ax"])
        self.assertEqual((target / "old.ax.scrambled").read_bytes(), broken)
        self.assertIn("old.ax doesn't decode to an HSP3 script and was written as stored, as old.ax.scrambled", out)

    def test_ax_that_the_program_may_not_read_is_unconfirmed(self):
        plain, start = script(), ("start.ax", script())
        hidden = scramble(plain, 13, 186, -1)
        older = archive([("a.ax", plain), start], ["a.ax", "start.ax"], older=True)

        def marked(stored):
            return pack(runtime_image(), archive([("a.ax", stored), start], ["a.ax", "start.ax"], stored=["a.ax"]))

        for name, data, is_told in (
            ("scrambled without the mark", program([("a.ax", hidden), start]), True),
            ("marked with a key of no runtime", marked(hidden), True),
            ("plain with the mark", marked(plain), True),
            ("no runtime to tell the key", archive([("a.ax", plain), start], ["a.ax"]), True),
            ("start.ax without the mark tells no key", program([("a.ax", plain), start], encrypted=["a.ax"]), True),
            ("marked for the other runtimes", marked(older[80:80 + len(plain)]), True),
            ("marked", program([("a.ax", plain), start], encrypted=["a.ax", "start.ax"]), False),
            ("plain", program([("a.ax", plain), start]), False),
            # What starts can only be a script.
            ("start.ax", archive([start], ["start.ax"]), False),
        ):
            with self.subTest(name=name), tempfile.TemporaryDirectory(dir=self.folder.name) as target:
                code, out, err = self.run_tool("extract", self.write(data), target)
                written = {name: (Path(target) / name).read_bytes() for name in os.listdir(target)}
                self.assertEqual(written.pop("start.ax"), plain)
                self.assertEqual((code, err.count("\n")), (2, 1) if is_told else (0, 0))
                if is_told:
                    self.assertEqual(written, {"a.ax.scrambled": data[-2 * len(plain):-len(plain)], "a.ax.unconfirmed": plain})
                    self.assertIn("a.ax decodes to a script that the program may not read and was written as stored, as "
                                  "a.ax.scrambled. a.ax.unconfirmed has what decoding it gives, which isn't confirmed\n",
                                  out.replace(os.linesep, "\n"))
                    self.assertIn("incomplete, with 1 of 2 files written as stored\n", err)
                else:
                    self.assertTrue(all(blob == plain for blob in written.values()))

    def test_names_of_an_unconfirmed_ax_are_unique(self):
        hidden = scramble(script(), 13, 186, -1)
        files = [("a.ax.unconfirmed", b"plain"), ("a.ax", hidden), ("A.ax", hidden), ("../b.ax", hidden),
                 ("start.ax", script())]
        with tempfile.TemporaryDirectory(dir=self.folder.name) as target:
            code, out, err = self.run_tool("extract", self.write(program(files)), target)
            self.assertEqual(sorted(os.listdir(target)), ["A.ax.scrambled~2", "A.ax.unconfirmed~3", "_b.ax.scrambled",
                                                          "_b.ax.unconfirmed", "a.ax.scrambled", "a.ax.unconfirmed",
                                                          "a.ax.unconfirmed~2", "start.ax"])
            self.assertEqual((Path(target) / "a.ax.unconfirmed").read_bytes(), b"plain")
        self.assertIn("as A.ax.scrambled~2. A.ax.unconfirmed~3 has", out)
        self.assertEqual(code, 2)
        self.assertIn("incomplete, with 3 of 5 files written as stored\n", err)

    def test_scrambled_start_without_mark_or_runtime_is_told(self):
        plain = script()
        hidden = scramble(plain, 13, 186, -1)
        for name, stored, encrypted, is_told in (("scrambled", hidden, (), True), ("plain", plain, (), False),
                                                 ("marked", plain, ["start.ax"], False)):
            path = self.write(archive([("start.ax", stored)], encrypted))
            for command in ("list", "script", "extract"):
                with self.subTest(name=name, command=command), tempfile.TemporaryDirectory(dir=self.folder.name) as target:
                    code, _, err = self.run_tool(command, path, *([target] if command == "extract" else []))
                    self.assertEqual((code, err.count("\n")), (0, int(is_told)), err)
                    self.assertEqual("an official runtime would read start.ax in the archive at 0x0 as stored and wouldn't start it\n"
                                     in err, is_told)
                    if command == "extract":
                        self.assertEqual((Path(target) / "start.ax").read_bytes(), plain)
        # One that doesn't decode isn't a script of this HSP, and another runtime can start it.
        path = self.write(archive([("start.ax", b"HSP2" + plain[4:])]))
        self.assertEqual(self.run_tool("list", path, "--archive=0")[::2], (0, ""))

    def test_japanese_names_are_read_as_the_packer_writes_them(self):
        path = self.write(program([("日本語.txt", b"text")]))
        code, out, err = self.run_tool("list", path)
        self.assertEqual((code, out.replace("\r\n", "\n")), (0, "4\t日本語.txt\n"), err)
        target = Path(self.folder.name) / "out"
        self.assertEqual(self.run_tool("extract", path, target)[0], 0)
        self.assertEqual(os.listdir(target), ["日本語.txt"])

    def test_encoding_that_the_names_fit_is_used_for_all_of_them(self):
        only_western, only_japanese = "café.txt".encode("cp1252"), "設定.txt".encode("cp932")
        for names, encoding, warning in (
            ([only_western], "cp1252", ""),
            ([only_japanese], "cp932", ""),
            # One name that fits only one of them settles the others.
            (["fähig.txt".encode("cp1252"), only_western], "cp1252", ""),
            (["日本語.txt".encode("cp932"), only_japanese], "cp932", ""),
            # A character for private use doesn't count as a fit.
            (["niño.txt".encode("cp1252")], "cp1252", ""),
            ([only_western, only_japanese], "cp932", "fit neither CP932 nor CP1252 throughout. Using cp932, with \\x"),
        ):
            with self.subTest(names=names):
                self.assert_names(names, encoding, warning)

    def test_names_that_fit_both_encodings_give_a_warning(self):
        for name, encoding in (("fähig.txt", "cp1252"), ("AÇÃO.TXT", "cp1252"), ("cœur.txt", "cp1252"), ("STRAßE", "cp1252"),
                               ("日本語.txt", "cp932"), ("テスト.txt", "cp932"), ("ﾃﾞﾓ.txt", "cp932"), ("齟齬", "cp932")):
            with self.subTest(name=name):
                self.assert_names([name.encode(encoding)], encoding, f"Using {encoding}. Use --name-encoding to override")

    def test_name_cut_in_the_middle_of_a_character_is_still_japanese(self):
        cut = "a日本語のファイル.txt".encode("cp932")[:16]
        self.assert_names([cut], "cp932", "Using cp932. Use --name-encoding to override")
        self.assert_names([cut, "設定.txt".encode("cp932")], "cp932", "")
        # Only the last of the 16 bytes can be half of a character.
        self.assert_names([cut[1:]], "cp1252", "")
        self.assert_names(["um_nome_que_é_é".encode("cp1252") + b"\xe9"], "cp1252", "Using cp1252")

    def test_encoding_asked_for_the_names_is_used_without_a_warning(self):
        for encoding in ("cp932", "cp1252"):
            with self.subTest(encoding=encoding):
                names = ["fähig.txt".encode("cp1252"), b"\x81.txt"]
                self.assert_names(names, encoding, "", "--name-encoding", encoding)

    def assert_names(self, names, encoding, warning, *options):
        path = self.write(archive([(name, b"text") for name in names]))
        # A byte that doesn't fit keeps its number, so different names stay different.
        expected = [name.decode(encoding, "backslashreplace") for name in names]
        code, out, err = self.run_tool("list", path, *options)
        self.assertEqual((code, out.splitlines()), (0, [f"4\t{name}" for name in expected]), err)
        self.assertIn(warning, err)
        self.assertEqual(bool(warning), bool(err), err)
        with tempfile.TemporaryDirectory(dir=self.folder.name) as target:
            code, _, extract_err = self.run_tool("extract", path, target, *options)
            self.assertEqual(code, 0)
            self.assertTrue(extract_err.startswith(err), extract_err)
            self.assertEqual("got another name" in extract_err, any("\\" in name for name in expected))
            self.assertEqual(sorted(os.listdir(target)), sorted(name.replace("\\", "_") for name in expected))

    def test_file_with_another_name_is_reported(self):
        renamed = "got another name, since the one in the archive is repeated or isn't safe to write"
        for files, count, lines in (
            ([("a.txt", b"1"), ("a.txt", b"2"), ("con", b"3")], "2 files", ["a.txt was written as a.txt~2", "con was written as _con"]),
            ([("x?", b"1")], "1 file", ["x? was written as x_"]),
            ([("a.txt", b"1"), ("b.txt", b"2")], "", []),
        ):
            with self.subTest(files=files):
                path = self.write(program(files))
                with tempfile.TemporaryDirectory(dir=self.folder.name) as target:
                    code, out, err = self.run_tool("extract", path, target)
                self.assertEqual(code, 0, err)
                self.assertEqual(out.splitlines()[1:], lines)
                self.assertEqual(err.count("\n"), bool(count))
                self.assertIn(f"{count} {renamed}" if count else "", err)

    def test_other_archives_without_a_script_make_the_result_incomplete(self):
        first, second, third = (archive([(name, b"text")]) for name in ("a.txt", "b.txt", "c.txt"))
        inside = archive([("in.dpm", second)])
        for data, offsets in ((first + second, [len(first)]), (first + second + third, [len(first), len(first + second)]),
                              (inside, []), (inside + third, [len(inside)]), (runtime_image() + first + second, None)):
            with self.subTest(offsets=offsets):
                path = self.write(data)
                start = len(runtime_image()) if offsets is None else 0
                offsets = [start + len(first)] if offsets is None else offsets
                count = f"there {'is 1 more archive' if len(offsets) == 1 else f'are {len(offsets)} more archives'} in the file"
                where = ", ".join(map(hex, offsets))
                with tempfile.TemporaryDirectory(dir=self.folder.name) as target:
                    for args, result in ((("list", path), "list"), (("extract", path, target), "extraction")):
                        code, out, err = self.run_tool(*args)
                        self.assertIn("in.dpm" if data.startswith(inside) else "a.txt", out + str(os.listdir(target)))
                        if offsets:
                            self.assertEqual(code, 2)
                            self.assertIn(f"the {result} is incomplete, since {count}. Look at each of them with "
                                          f"--archive=OFFSET, at {where}\n", err)
                            self.assertEqual(err.count("\n"), 1)
                        else:
                            self.assertEqual((code, err), (0, ""))
        code, out, _ = self.run_tool("list", self.write(first + second), f"--archive={len(first)}")
        self.assertEqual((code, out.splitlines()), (0, ["4\tb.txt"]))

    def test_both_reasons_for_an_incomplete_extraction_are_told(self):
        data = archive([("a.ax", b"text")]) + archive([("b.txt", b"text")])
        code, _, err = self.run_tool("extract", self.write(data), os.path.join(self.folder.name, "out"))
        self.assertEqual(code, 2)
        self.assertIn("incomplete, with 1 of 1 files written as stored, and since there is 1 more archive in the file", err)

    def test_bytes_that_no_file_has_are_reported(self):
        files = [("a.txt", b"text"), ("start.ax", script())]
        whole = archive(files)
        for data, count, first in ((whole, 0, 0), (archive(files, gap=1), "1 byte", 80), (archive(files, gap=9) + b"end", "12 bytes", 80),
                                   (whole + b"more", "4 bytes", len(whole))):
            with self.subTest(count=count):
                image = runtime_image()
                path = self.write(pack(image, data))
                code, _, err = self.run_tool("list", path)
                self.assertEqual(code, 0)
                verb = "is" if count == "1 byte" else "are"
                self.assertEqual(err.replace("hsp-unpack: warning, ", "hsp-unpack warning. "),
                                 count and f"hsp-unpack warning. {count} after the table of the archive, from "
                                 f"{len(image) + first:#x} on, {verb} in none of its files\n" or "")

    def test_names_that_read_the_same_are_all_kept(self):
        # CP932 has the not sign in three places.
        path = self.write(archive([(b"\x81\xca.x", b"one"), (b"\xfa\x54.x", b"two"), (b"\xee\xf9.x", b"three")]))
        target = Path(self.folder.name) / "out"
        code, _, err = self.run_tool("extract", path, target, "--name-encoding", "cp932")
        self.assertEqual(code, 0)
        self.assertIn("2 files got another name", err)
        self.assertEqual({path.name: path.read_bytes() for path in target.iterdir()},
                         {"￢.x": b"one", "￢.x~2": b"two", "￢.x~3": b"three"})

    def test_names_that_windows_takes_for_one_are_numbered(self):
        # A sigma at the end of a word has another lowercase.
        taken = {}
        self.assertEqual([hsp.unique_name(name, taken) for name in ("ΑΣ", "ασ", "A", "a")], ["ΑΣ", "ασ~2", "A", "a~2"])

    def test_entries_that_share_their_bytes_are_refused(self):
        data = bytearray(program([(f"{index}.bin", bytes(0x10000)) for index in range(4)]))
        for index in range(4):
            struct.pack_into("<I", data, data.index(b"%d.bin" % index) + 24, 0)
        target = Path(self.folder.name) / "out"
        code, _, err = self.run_tool("extract", self.write(bytes(data[:-0x30000])), target)
        self.assertEqual(code, 2)
        self.assertIn("overlap", err)
        self.assertFalse(target.exists())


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
        for data in (ax + b"trailer", ax[:-1], archive([("start.ax", ax[:-1])])):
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
        data = program([("bg.bmp", b"BM")], fill=decoy)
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
