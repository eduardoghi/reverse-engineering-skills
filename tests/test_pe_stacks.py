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

TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "pe-stacks")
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
        sample = (1.0, self.at["hot_leaf"] + 1, struct.pack("<2I", *words))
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
        samples = [(1.0, self.at["hot_leaf"], b""), (1.0, self.at["hot_leaf"] + 0x30, b"")]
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
            dll = os.path.join(self.tmp.name, "hot.dll")
            self.at = build(dll)
            self.maps = self.write("maps", "10000000-10003000 r-xp 00000000 08:01 1 %s\n" % dll)

        def write(self, name, text):
            path = os.path.join(self.tmp.name, name)
            with open(path, "w") as output:
                output.write(text)
            return path

        def run_tool(self, perf):
            os.chmod(self.write("perf", "#!/bin/sh\n" + perf), 0o755)
            env = dict(os.environ, PATH=self.tmp.name + os.pathsep + os.environ["PATH"])
            return subprocess.run([sys.executable, TOOL, "--maps", self.maps, "perf.data"], capture_output=True,
                                  text=True, env=env, timeout=60)

        def dump(self, cpu, ip, ustack=True):
            """One sample with a copy of the stack, as perf script -D prints it, with the CPU first when cpu is
            given, as perf record -a and --sample-cpu do."""
            stack = struct.pack("<I", self.at["after_call_eax"])
            event = bytes(16) + struct.pack("<Q", len(stack)) + stack
            raw = "".join(".  %04x:  %s  ....\n" % (start, " ".join("%02x" % b for b in event[start:start + 16]))
                          for start in range(0, len(event), 16))
            text = ("\n. ... raw event: size %d bytes\n%s\n%s5000000000 0x10 [0x40]: PERF_RECORD_SAMPLE(IP, 0x2):"
                    " 1/1: %s period: 1 addr: 0\n... ustack: size %d, offset 0x18\n"
                    % (len(event), raw, cpu, ip, len(stack)))
            if not ustack:
                text = text[:text.index("... ustack")]
            return "cat '%s'\n" % self.write("dump" if ustack else "dump-nostack", text)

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


if __name__ == "__main__":
    unittest.main()
