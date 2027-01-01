"""Tests for bin/pe-stacks against a small 32-bit DLL built here.

The DLL holds the code shapes a stack scan meets, which are return addresses right after call
rel32 and after call r/m32 of each length, and words that only look like them, such as the address
after the call to HandleFinally of a Delphi try block, a far call and a call whose target is
outside the code. perf isn't needed, since the tests read the frames of one sample as pe-stacks
does. SamplesTest runs
pe-stacks with a stand-in for perf, a shell script, so it runs on Linux only. Run with
`python3 -m unittest discover -s tests`. Needs pefile.
"""
import argparse
import contextlib
import importlib.machinery
import io
import importlib.util
import os
import struct
import subprocess
import sys
import tempfile
import unittest

try:
    import pefile  # noqa: F401
except ImportError:
    raise unittest.SkipTest("pe-stacks needs the pefile module")

from tools import python_tool

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
TOOL = python_tool("pe-stacks")
BASE, TEXT_RVA, EDATA_RVA = 0x10000000, 0x1000, 0x2000


def load_tool():
    loader = importlib.machinery.SourceFileLoader("pe_stacks", TOOL)
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader("pe_stacks", loader))
    loader.exec_module(module)
    return module


def build(path):
    """Write the DLL and return the address of each word and function the tests use, by name."""
    text, at = bytearray(b"\xcc" * 0x200), {}

    def put(offset, raw, name=None):
        text[offset:offset + len(raw)] = raw
        if name:
            at[name] = BASE + TEXT_RVA + offset + len(raw)

    va = BASE + TEXT_RVA
    # outer calls middle, middle calls hot_leaf, which loops without calling anything.
    put(0x00, b"\x55\x8b\xec\xe8" + struct.pack("<i", 0x20 - 0x08), "after_call_rel32")
    put(0x08, b"\x5d\xc3")
    put(0x20, b"\xff\xd0", "after_call_eax")                                 # call eax
    put(0x22, b"\xff\x50\x10", "after_call_disp8")                           # call [eax + 0x10]
    put(0x25, b"\xff\x54\x24\x08", "after_call_sib_disp8")                   # call [esp + 8]
    put(0x29, b"\xff\x15" + struct.pack("<I", va + 0x100), "after_call_abs")  # call [abs]
    put(0x2f, b"\xff\x94\x81" + struct.pack("<I", 0x40), "after_call_sib_disp32")  # call [ecx + eax*4 + 0x40]
    put(0x40, b"\x40\xeb\xfd", None)                                         # hot_leaf, inc eax; jmp
    # Delphi's finally calls HandleFinally, then returns into the next handler (e8 ... ef ff c3).
    put(0x50, b"\xe8\x00\x00\xef\xff\xc3", "after_finally")
    put(0x58, b"\xff\x59\xc3", "after_far_call")                             # FF /3, here pop ecx; ret
    put(0x60, b"\xe8" + struct.pack("<i", 0x7000000), "after_call_outside")   # call rel32 out of the code
    # mov eax, 0xD0FF0000 ends with ff d0, the bytes of call eax, which a stack scan can't tell apart.
    put(0x70, b"\x90\x90\xb8\x00\x00\xff\xd0", "after_mov_with_call_bytes")
    at["hot_leaf"], at["middle"], at["outer"] = va + 0x40, va + 0x20, va

    names = [b"hot_leaf", b"middle", b"outer"]
    edata = bytearray(0x100)
    name_rvas, pos = [], 0x60
    for name in names:
        name_rvas.append(EDATA_RVA + pos)
        edata[pos:pos + len(name) + 1] = name + b"\0"
        pos += len(name) + 1
    dll_name = EDATA_RVA + pos
    edata[pos:pos + 8] = b"hot.dll\0"
    functions = [at[n.decode()] - BASE for n in names]
    struct.pack_into("<IIHHIIIIIII", edata, 0, 0, 0, 0, 0, dll_name, 1, 3, 3,
                     EDATA_RVA + 0x28, EDATA_RVA + 0x34, EDATA_RVA + 0x40)
    struct.pack_into("<3I", edata, 0x28, *functions)
    struct.pack_into("<3I", edata, 0x34, *name_rvas)
    struct.pack_into("<3H", edata, 0x40, 0, 1, 2)

    sections = [(b".text", TEXT_RVA, bytes(text), 0x60000020), (b".edata", EDATA_RVA, bytes(edata), 0x40000040)]
    optional = struct.pack("<HBBIIIIIIIIIHHHHHHIIIIHHIIIIII", 0x10B, 2, 25, 0x200, 0x200, 0, 0, TEXT_RVA, EDATA_RVA,
                           BASE, 0x1000, 0x200, 4, 0, 0, 0, 4, 0, 0, 0x3000, 0x400, 0, 2, 0,
                           0x100000, 0x1000, 0x100000, 0x1000, 0, 16)
    optional += struct.pack("<II", EDATA_RVA, 0x100) + bytes(8 * 15)
    header = bytearray(0x400)
    header[0:2] = b"MZ"
    struct.pack_into("<I", header, 0x3C, 0x80)
    coff = struct.pack("<HHIIIHH", 0x14C, len(sections), 0, 0, 0, len(optional), 0x2102)
    header[0x80:0x80 + 4 + len(coff) + len(optional)] = b"PE\0\0" + coff + optional
    pos = 0x80 + 4 + len(coff) + len(optional)
    for i, (name, rva, body, chars) in enumerate(sections):
        header[pos:pos + 40] = struct.pack("<8sIIIIIIHHI", name, len(body), rva, 0x200, 0x400 + 0x200 * i,
                                           0, 0, 0, 0, chars)
        pos += 40
    with open(path, "wb") as fh:
        fh.write(header + b"".join(body + bytes(0x200 - len(body)) for _, _, body, _ in sections))
    return at


class FramesTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        path = os.path.join(cls.tmp.name, "hot.dll")
        cls.at = build(path)
        cls.tool = load_tool()
        maps = [f"{BASE:x}-{BASE + 0x3000:x} r-xp 00000000 00:00 0 {path}"]
        cls.ranges = cls.tool.load_images(maps)
        cls.starts = [r[0] for r in cls.ranges]

    @classmethod
    def tearDownClass(cls):
        # pefile keeps the file mapped until close(), and Windows can't delete an open file.
        for img in {img for _, _, img in cls.ranges}:
            img.pe.close()
        cls.tmp.cleanup()

    def frames(self, ip, *words):
        return self.tool.frames_of(self.ranges, self.starts, ip, struct.pack(f"<{len(words)}I", *words))

    def test_version_says_which_one_runs(self):
        result = subprocess.run([sys.executable, TOOL, "--version"], capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertRegex(result.stdout.decode("utf-8").replace("\r\n", "\n"), r"\Ape-stacks (\(Python\)|[0-9.]+ \(Rust\))\n\Z")

    def test_a_line_of_the_maps_that_maps_nothing_is_skipped(self):
        lines = "", "# maps of the game", "# maps of the game while it was slow", "---- saved at noon ----"
        self.assertEqual(self.tool.load_images(lines), [])

    def test_the_running_function_is_the_innermost_frame(self):
        frames, running = self.frames(self.at["hot_leaf"] + 1, self.at["after_call_eax"], self.at["after_call_rel32"])
        self.assertTrue(running)
        self.assertEqual(frames, ["hot.dll!hot_leaf+1", "hot.dll!middle+2", "hot.dll!outer+8"])

    def test_an_ip_outside_the_images_adds_no_frame(self):
        frames, running = self.frames(0x7000, self.at["after_call_rel32"])
        self.assertFalse(running)
        self.assertEqual(frames, ["hot.dll!outer+8"])

    def test_return_address_after_each_call_encoding(self):
        image = self.ranges[0][2]
        for name in ("after_call_rel32", "after_call_eax", "after_call_disp8", "after_call_sib_disp8",
                     "after_call_abs", "after_call_sib_disp32"):
            with self.subTest(word=name):
                self.assertTrue(image.follows_call(self.at[name]))

    def test_report_tells_the_running_function_from_candidates(self):
        # Only the instruction pointer is known. The stack words after call bytes are candidates,
        # such as the one after the immediate of mov eax, 0xD0FF0000.
        args = argparse.Namespace(t0=0, t1=float("inf"), module=None, depth=4, top=25, all=True)
        words = (self.at["after_mov_with_call_bytes"], self.at["after_call_eax"])
        sample = (1.0, 1, self.at["hot_leaf"] + 1, struct.pack("<2I", *words))
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.tool.report([sample], self.ranges, args)
        text = out.getvalue()
        running = text.split("running code, from the instruction pointer:\n")[1].split("\n\n")[0]
        self.assertEqual(running.strip().split()[-1], "hot.dll!hot_leaf+...")
        self.assertIn("code on the stack, from return-address candidates (inclusive):", text)
        self.assertIn("1  ip hot.dll!hot_leaf+1  <  hot.dll!hot_leaf+37  <  hot.dll!middle+2", text)

    def test_summary_doesnt_name_code_past_an_export_after_it(self):
        # The ip is known and its function isn't: code after the start of hot_leaf can be a private
        # function that follows it, so only a sample right at the export counts as hot_leaf.
        args = argparse.Namespace(t0=0, t1=float("inf"), module=None, depth=4, top=25, all=True)
        samples = [(1.0, 1, self.at["hot_leaf"], b""), (1.0, 1, self.at["hot_leaf"] + 0x30, b"")]
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.tool.report(samples, self.ranges, args)
        running = out.getvalue().split("running code, from the instruction pointer:\n")[1].split("\n\n")[0]
        self.assertEqual(sorted(line.split()[-1] for line in running.strip().split("\n")),
                         ["hot.dll!hot_leaf", "hot.dll!hot_leaf+..."])
        self.assertIn("name+... is code past its start", out.getvalue())

    def test_words_that_only_look_like_return_addresses(self):
        image = self.ranges[0][2]
        for name in ("after_finally", "after_far_call", "after_call_outside"):
            with self.subTest(word=name):
                self.assertFalse(image.follows_call(self.at[name]))


if sys.platform.startswith("linux"):
    class SamplesTest(unittest.TestCase):
        """What pe-stacks reads from the text of perf script -D."""

        def setUp(self):
            self.tmp = tempfile.TemporaryDirectory()
            self.addCleanup(self.tmp.cleanup)
            self.dll = os.path.join(self.tmp.name, "hot.dll")
            self.at = build(self.dll)
            self.maps = self.write("maps", "10000000-10003000 r-xp 00000000 08:01 1 %s\n" % self.dll)

        def write(self, name, text):
            path = os.path.join(self.tmp.name, name)
            with open(path, "w") as output:
                output.write(text)
            return path

        def run_tool(self, perf, data="perf.data", *options):
            os.chmod(self.write("perf", "#!/bin/sh\n" + perf), 0o755)
            env = dict(os.environ, PATH=self.tmp.name + os.pathsep + os.environ["PATH"])
            return subprocess.run([sys.executable, TOOL, "--maps", self.maps, data, *options], capture_output=True,
                                  text=True, env=env, timeout=60)

        def recorded(self, ips, *options):
            """Run the tool on one sample at each address, from a perf.data file and, for a pe-stacks that
            asks perf to read it, from what perf script -D prints for the same samples."""
            stack = struct.pack("<I", self.at["after_call_eax"])
            records = b""
            # An address alone is a sample at second 5.
            ips = [ip if isinstance(ip, tuple) else (ip, 5) for ip in ips]
            for ip, second in ips:
                # IP, TID, TIME, PERIOD, the ABI of no registers, then the copy of the stack and how much of it was used.
                body = struct.pack("<QIIQQQQ", ip, 1, 1, second * 10**9, 1, 0, len(stack)) + stack
                body += struct.pack("<Q", len(stack))
                records += struct.pack("<IHH", 9, 2, 8 + len(body)) + body
            event = bytearray(128 + 16)  # the attributes and where the identifiers are, which are none
            struct.pack_into("<Q", event, 24, 1 | 2 | 4 | 256 | 4096 | 8192)
            header = b"PERFILE2" + struct.pack("<QQQQQQQQ", 104, len(event), 104, len(event), 104 + len(event),
                                               len(records), 0, 0) + bytes(32)
            data = os.path.join(self.tmp.name, "perf.data")
            with open(data, "wb") as output:
                output.write(header + event + records)
            perf = "".join(self.dump("", "%#x" % ip, process=1, name=str(i), second=second)
                           for i, (ip, second) in enumerate(ips))
            return self.run_tool(perf, data, *options)

        def dump(self, cpu, ip, ustack=True, process=1, name="", second=5):
            """One sample with a copy of the stack, as perf script -D prints it, with the CPU first when cpu is
            given, as perf record -a and --sample-cpu do."""
            stack = struct.pack("<I", self.at["after_call_eax"])
            event = bytes(16) + struct.pack("<Q", len(stack)) + stack
            raw = "".join(".  %04x:  %s  ....\n" % (start, " ".join("%02x" % b for b in event[start:start + 16]))
                          for start in range(0, len(event), 16))
            text = ("\n. ... raw event: size %d bytes\n%s\n%s%d 0x10 [0x40]: PERF_RECORD_SAMPLE(IP, 0x2):"
                    " %d/1: %s period: 1 addr: 0\n... ustack: size %d, offset 0x18\n"
                    % (len(event), raw, cpu, second * 10**9, process, ip, len(stack)))
            if not ustack:
                text = text[:text.index("... ustack")]
            return "cat '%s'\n" % self.write("dump-%d-%d-%s" % (process, ustack, name), text)

        def test_no_sample_is_an_error_and_not_an_empty_report(self):
            hot = "%#x" % self.at["hot_leaf"]
            for name, perf, message in (
                    ("fails", "echo incompatible file >&2\nexit 255\n", "incompatible file"),
                    # A recording damaged in the middle gives samples before perf script fails.
                    ("fails later", self.dump("", hot) + "exit 1\n", "perf script failed"),
                    ("silent", "exit 0\n", "the recording has no sample"),
                    ("no stack", self.dump("", hot, ustack=False), "record with --call-graph=dwarf")):
                with self.subTest(name):
                    done = self.run_tool(perf)
                    self.assertEqual((done.returncode, done.stdout), (1, ""), done.stderr)
                    self.assertIn(message, done.stderr)
                    self.assertIn("no report", done.stderr)

        def test_a_line_with_the_cpu_first_or_the_address_zero_is_read(self):
            hot = "%#x" % self.at["hot_leaf"]
            for name, cpu, ip in (("cpu", "9 ", hot), ("zero", "", "0")):
                with self.subTest(name):
                    done = self.run_tool(self.dump(cpu, ip))
                    self.assertEqual(done.returncode, 0, done.stderr)
                    self.assertIn("1 samples of 32-bit code", done.stdout)
                    self.assertIn("hot.dll!middle+2", done.stdout)

        def test_a_file_that_is_also_mapped_as_data_is_read_where_its_code_runs(self):
            data = "00100000-00101000 r--p 00000000 08:01 1 %s\n" % self.dll
            code = ("%x-%x r--p 00000000 08:01 1 %s\n%x-%x r-xp 00000000 00:00 0\n"
                    % (BASE, BASE + 0x1000, self.dll, BASE + TEXT_RVA, BASE + EDATA_RVA))
            for name, maps in (("data first", data + code), ("data last", code + data.replace("001", "201")),
                               ("no executable memory", code.replace("r-xp", "rw-p") + data.replace("001", "201"))):
                with self.subTest(name):
                    self.maps = self.write("maps", maps + "\n")
                    done = self.run_tool(self.dump("", "%#x" % (self.at["hot_leaf"] + 1)))
                    self.assertIn("ip hot.dll!hot_leaf+1  <  hot.dll!middle+2\n", done.stdout, done.stderr)

        def test_code_of_another_image_after_the_data_is_not_taken_for_its_own(self):
            # The packed file has a second code section past its end, where the maps have hot.dll.
            packed = os.path.join(self.tmp.name, "packed.dll")
            with open(self.dll, "rb") as dll:
                content = bytearray(dll.read()) + bytes(0x1000)
            struct.pack_into("<II", content, 0x80 + 24 + 224 + 40 + 8, 0x1000, 0x21000)
            struct.pack_into("<I", content, 0x80 + 24 + 224 + 40 + 36, 0x60000020)
            with open(packed, "wb") as dll:
                dll.write(content)
            line = "%x-%x %s 00000000 08:01 1 %s\n"
            code = "%x-%x r-xp 00000000 00:00 0\n"
            for name, data in (("with NX", "r--p"), ("without NX", "r-xp")):
                with self.subTest(name):
                    self.maps = self.write("maps", "".join((
                        line % (0x200000, 0x201000, data, packed), code % (0x201000, 0x202000),
                        line % (BASE - 0x20000, BASE - 0x1E000, data, packed),
                        line % (BASE, BASE + 0x1000, data, self.dll), code % (BASE + TEXT_RVA, BASE + EDATA_RVA))))
                    done = self.run_tool(self.dump("", "%#x" % (self.at["hot_leaf"] + 1)))
                    self.assertIn("ip hot.dll!hot_leaf+1  <  hot.dll!middle+2\n", done.stdout, done.stderr)

        def test_a_section_without_a_virtual_size_has_the_size_of_its_data(self):
            with open(self.dll, "r+b") as dll:
                dll.seek(0x80 + 24 + 224 + 8)
                dll.write(bytes(4))
            done = self.run_tool(self.dump("", "%#x" % (self.at["hot_leaf"] + 1)))
            self.assertIn("ip hot.dll!hot_leaf+1  <  hot.dll!middle+2\n", done.stdout, done.stderr)

        def missing_images(self, *names):
            """Add to the maps images that aren't there, below hot.dll. Returns their paths."""
            paths = [os.path.join(self.tmp.name, name) for name in names]
            with open(self.maps, "a") as maps:
                for i, path in enumerate(paths):
                    maps.write("%x-%x r--p 00000000 08:01 1 %s\n" % (0x200000 + i * 0x10000, 0x201000 + i * 0x10000, path))
            return paths

        def test_images_that_cannot_be_read_are_counted_in_one_line(self):
            self.write("broken.EXE", "MZ and nothing else")
            program = self.missing_images("gone.dll", "broken.EXE (deleted)", "old.dll (deleted)")[1]
            # A file of another kind that was deleted, and an image above 4 GB, have no 32-bit code to name.
            self.missing_images("font.ttf (deleted)")
            with open(self.maps, "a") as maps:
                maps.write("100000000-100001000 r--p 00000000 08:01 1 %s\n" % os.path.join(self.tmp.name, "wide.dll"))
            done = self.recorded([self.at["hot_leaf"] + 1])
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertEqual(done.stderr, "pe-stacks: couldn't read 3 of the 4 images in the maps, so their frames are "
                             "missing, among them %s\n" % program)
            self.assertIn("1 samples of 32-bit code\n3 images couldn't be read, so their frames are missing. "
                          "0 of the samples ran outside the images read\n", done.stdout)
            # One more sample, in the memory of the first missing image.
            self.assertIn(" 1 of the samples ran outside the images read\n",
                          self.recorded([self.at["hot_leaf"] + 1, 0x200010]).stdout)
            self.assertIn("ip hot.dll!hot_leaf+1  <  hot.dll!middle+2\n", done.stdout)

        def test_the_path_of_a_missing_image_is_escaped(self):
            first = self.missing_images("go\x1bne\x0c.dll")[0]
            done = self.recorded([self.at["hot_leaf"] + 1])
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn("couldn't read 1 of the 2 images in the maps, so their frames are missing, among them %s\n"
                          % first.replace("\x1b", "\\u001b").replace("\x0c", "\\u000c"), done.stderr)

        def test_without_a_missing_program_the_first_missing_image_is_named(self):
            first = self.missing_images("gone.dll", "old.dll")[0]
            done = self.recorded([self.at["hot_leaf"] + 1])
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn("missing, among them %s\n" % first, done.stderr)

        def test_an_image_of_module_with_a_copy_that_was_read_is_no_failure(self):
            os.mkdir(os.path.join(self.tmp.name, "other"))
            self.missing_images(os.path.join("other", "hot.dll"))
            done = self.recorded([self.at["hot_leaf"] + 1], "--module", "hot.dll")
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn("ip hot.dll!hot_leaf+1", done.stdout)

        def test_the_image_of_module_that_cannot_be_read_is_a_failure(self):
            self.missing_images("gone.dll", "old.dll (deleted)")
            for module in ("gone.dll", "old.dll"):
                with self.subTest(module):
                    done = self.recorded([self.at["hot_leaf"] + 1], "--module", module)
                    self.assertEqual(done.returncode, 1, done.stderr)
                    self.assertIn("running code, from the instruction pointer:", done.stdout)
                    self.assertIn("pe-stacks: no path starts at %s, the image of --module, since it couldn't be read\n" % module,
                                  done.stderr)
            # An image that was read is no failure.
            done = self.recorded([self.at["hot_leaf"] + 1], "--module", "hot.dll")
            self.assertEqual(done.returncode, 0, done.stderr)

        def test_a_module_that_no_image_of_the_maps_is_named_after_is_a_failure(self):
            # The name is compared as it is.
            for module in ("other.dll", "HOT.DLL", "hot"):
                with self.subTest(module):
                    done = self.recorded([self.at["hot_leaf"] + 1], "--module", module)
                    self.assertEqual(done.returncode, 1, done.stderr)
                    self.assertIn("running code, from the instruction pointer:", done.stdout)
                    self.assertIn("(none)", done.stdout)
                    self.assertEqual(done.stderr, "pe-stacks: no path starts at %s, the image of --module, since none of the "
                                     "images whose code was read has that name\n" % module)
            # The maps have the image, and its suffix isn't one of those that are read.
            plugin = os.path.join(self.tmp.name, "plugin.asi")
            os.symlink(self.dll, plugin)
            with open(self.maps, "a") as maps:
                maps.write("20000000-20003000 r-xp 00000000 08:01 1 %s\n" % plugin)
            done = self.recorded([self.at["hot_leaf"] + 1], "--module", "plugin.asi")
            self.assertEqual(done.returncode, 1, done.stderr)
            self.assertIn("since none of the images whose code was read has that name\n", done.stderr)
            # An image that was read is no failure when no sample is in it, and an empty name asks for none.
            for ip, module in ((0x200000, "hot.dll"), (self.at["hot_leaf"] + 1, "")):
                done = self.recorded([ip], "--module", module)
                self.assertEqual((done.returncode, done.stderr), (0, ""), done.stdout)

        def test_maps_with_no_image_that_can_be_read_give_no_report(self):
            for name, maps in (("empty", ""), ("no image", "10000000-10003000 r-xp 00000000 00:00 0\n"),
                               ("gone", "10000000-10003000 r-xp 00000000 08:01 1 %s.gone.dll\n" % self.dll)):
                with self.subTest(name):
                    self.maps = self.write("maps", maps)
                    done = self.recorded([self.at["hot_leaf"] + 1])
                    self.assertEqual((done.returncode, done.stdout), (1, ""), done.stderr)
                    self.assertIn("maps: no 32-bit PE image with code. Read the maps while the program is running.",
                                  done.stderr)

        def test_a_window_without_samples_of_32_bit_code_gives_no_report(self):
            for name, ips, options in (("time", [self.at["hot_leaf"]], ["--from", "100"]), ("64-bit", [1 << 40], [])):
                with self.subTest(name):
                    done = self.recorded(ips, *options)
                    self.assertEqual((done.returncode, done.stdout), (1, ""), done.stderr)
                    self.assertIn("none of the 1 samples is of 32-bit code in the time asked for", done.stderr)

        def test_samples_of_64_bit_code_left_out_are_said(self):
            done = self.recorded([self.at["hot_leaf"] + 1, 1 << 40])
            self.assertEqual((done.returncode, done.stderr), (0, ""))
            self.assertIn("1 samples of 32-bit code\n1 samples of 64-bit code left out\n", done.stdout)
            # Only the ones of the time asked for are counted.
            done = self.recorded([self.at["hot_leaf"] + 1, 1 << 40, (1 << 40, 200)], "--to", "100")
            self.assertIn("1 samples of 32-bit code\n1 samples of 64-bit code left out\n", done.stdout, done.stderr)

        def test_samples_of_more_than_one_process_are_said(self):
            hot = "%#x" % self.at["hot_leaf"]
            message = "samples of 2 processes, and the names come from the maps of one"
            for others, said in (((1,), False), ((-1,), False), ((2, 2), True)):
                with self.subTest(others):
                    done = self.run_tool("".join(self.dump("", hot, process=p) for p in (1, *others)))
                    self.assertIn("%d samples of 32-bit code" % (1 + len(others)), done.stdout)
                    self.assertEqual(message in done.stdout, said, done.stdout)


if __name__ == "__main__":
    unittest.main()
