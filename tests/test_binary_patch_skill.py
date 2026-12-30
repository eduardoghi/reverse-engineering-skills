"""Tests for the unicorn part of skills/binary-patch/SKILL.md.

The Python blocks of the text run as they are written, over small pieces of machine code. The other tests
hold the behavior of unicorn that the text around the blocks relies on, with the pinned release.
"""
import os
import re
import struct
import textwrap
import traceback
import unittest
from pathlib import Path
from types import SimpleNamespace

try:
    import unicorn
    from unicorn import x86_const
except ImportError:
    unicorn = None

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
SKILL = Path(__file__).resolve().parent.parent / "skills" / "binary-patch" / "SKILL.md"
CAVE, DATA, TARGET = 0x401000, 0x402000, 0x405000
STACK, RET, TEB = 0x20000000, 0x30000000, 0x7FFDE000

RETURN = "c3"
# push ebx; mov ebx, 4; call TARGET; add ebx, eax; call TARGET; add eax, ebx; pop ebx; ret
TWO_CALLS = "53 bb04000000 e8f53f0000 01c3 e8ee3f0000 01d8 5b c3"
# mov ecx, 1; mov edx, 2; call TARGET; ret
ONE_CALL = "b901000000 ba02000000 e8f13f0000 c3"
# Builds an exception frame, reads the chain before it and its top, and takes the frame down
FRAME = "31c0 6811111111 64ff30 648920 8b1424 648b18 648f00 59 c3"
# fnstcw [DATA]; fldcw [DATA]; fld1; fidiv dword [DATA + 4]; fstp tbyte [DATA + 8]; ret
THIRD = "9b d93d00204000 d92d00204000 d9e8 da3504204000 db3d08204000 c3"
# mov ecx, 400; dec ecx and jump back while it isn't zero; ret
COUNTDOWN = "b990010000 49 75fd c3"
ENDLESS = "ebfe"


def block(marker):
    """The one Python block of the skill that holds the marker, without its indentation."""
    blocks = re.findall(r"^ *```python\n(.*?)^ *```", SKILL.read_text(encoding="utf-8"), re.MULTILINE | re.DOTALL)
    found = [textwrap.dedent(code) for code in blocks if marker in code]
    if len(found) != 1:
        raise LookupError(f"{len(found)} Python blocks of the skill hold {marker!r}")
    return found[0]


@unittest.skipIf(unicorn is None, "needs unicorn")
class SkillText(unittest.TestCase):
    def harness(self, code, results=()):
        """Runs the harness of the text over the code and returns its names, with the emulator in mu."""
        page = bytes.fromhex(code).ljust(0x1000, b"\xcc")
        names = dict(CAVE=CAVE, DATA=DATA, STACK=STACK, RET=RET, TEB=TEB, results={TARGET: list(results)},
                     pe=SimpleNamespace(read=lambda va, size: page[va - CAVE:][:size]))
        exec(block("def fake(uc"), names)
        return names

    def failed_check(self, code):
        """The line of the harness that rejects the code."""
        try:
            self.harness(code)
        except AssertionError as error:
            return block("def fake(uc").splitlines()[traceback.extract_tb(error.__traceback__)[-1].lineno - 1]
        return "none"

    def run_code(self, mu, code, flush=True, **limits):
        """Writes the code over the cave and calls it as the harness does. Returns eax."""
        mu.mem_write(CAVE, bytes.fromhex(code))
        if flush:
            mu.ctl_flush_tb()
        mu.mem_write(STACK - 4, struct.pack("<I", RET))
        mu.reg_write(x86_const.UC_X86_REG_ESP, STACK - 4)
        mu.emu_start(CAVE, RET, **limits)
        return mu.reg_read(x86_const.UC_X86_REG_EAX)

    def returned(self, mu):
        return mu.reg_read(x86_const.UC_X86_REG_EIP) == RET

    def test_the_harness_accepts_a_correct_cave(self):
        names = self.harness(TWO_CALLS, (10, 200))
        self.assertEqual(names["mu"].reg_read(x86_const.UC_X86_REG_EAX), 214)
        self.assertEqual(names["results"], {TARGET: []})

    def test_the_fake_callee_changes_the_volatile_registers(self):
        mu = self.harness(ONE_CALL, (0,))["mu"]
        self.assertEqual(mu.reg_read(x86_const.UC_X86_REG_ECX), 0xBAD0BAD0)
        self.assertEqual(mu.reg_read(x86_const.UC_X86_REG_EDX), 0xBAD1BAD1)

    def test_the_harness_rejects_a_cave_that_breaks_a_rule(self):
        self.assertRegex(block("def fake(uc"), r"emu_start\(.*count=")     # or the last case never ends
        for register, reason, code in (("ESP", "ret 4 leaves the stack off", "c20400"),
                                       ("EBX", "ebx changes", "bb01000000 c3"),
                                       ("EIP", "count stops a loop", ENDLESS)):
            with self.subTest(reason):
                self.assertIn(f"assert mu.reg_read(UC_X86_REG_{register})", self.failed_check(code))

    def test_an_exception_frame_through_the_segment(self):
        names = self.harness(RETURN)
        exec(block("msr_write"), names)
        mu = names["mu"]
        for _ in range(2):
            self.run_code(mu, FRAME)
            self.assertTrue(self.returned(mu))
            self.assertEqual(mu.reg_read(x86_const.UC_X86_REG_EDX), 0xFFFFFFFF)     # the chain before the frame
            self.assertEqual(mu.reg_read(x86_const.UC_X86_REG_EBX), STACK - 12)     # fs:[0] with the frame on
            self.assertEqual(mu.reg_read(x86_const.UC_X86_REG_ECX), 0x11111111)     # the handler, popped last
            self.assertEqual(mu.reg_read(x86_const.UC_X86_REG_ESP), STACK)
            self.assertEqual(mu.mem_read(TEB, 4), b"\xff\xff\xff\xff")

    def test_the_base_register_alone_does_not_give_the_segment(self):
        mu = self.harness(RETURN)["mu"]
        mu.mem_map(TEB, 0x1000)
        try:
            mu.reg_write(x86_const.UC_X86_REG_FS_BASE, TEB)
        except unicorn.UcError:
            pass
        with self.assertRaises(unicorn.UcError):
            self.run_code(mu, FRAME)

    def test_code_that_ran_stays_until_the_cache_is_removed(self):
        mu = self.harness(RETURN)["mu"]
        self.assertEqual(self.run_code(mu, "b801000000 c3"), 1)
        self.assertEqual(self.run_code(mu, "b802000000 c3", flush=False), 1)
        mu.ctl_remove_cache(CAVE, CAVE + 6)
        self.assertEqual(self.run_code(mu, "b802000000 c3", flush=False), 2)

    def test_a_late_hook_needs_the_flush(self):
        mu, seen = self.harness(RETURN)["mu"], []
        self.run_code(mu, RETURN)
        mu.hook_add(unicorn.UC_HOOK_BLOCK, lambda uc, address, size, data: seen.append(address))
        self.run_code(mu, RETURN, flush=False)
        self.assertEqual(seen, [])
        self.run_code(mu, RETURN)
        self.assertEqual(seen, [CAVE])

    def test_a_late_count_needs_the_flush(self):
        mu = self.harness(RETURN)["mu"]
        self.run_code(mu, COUNTDOWN)
        self.run_code(mu, COUNTDOWN, flush=False, count=100)
        self.assertTrue(self.returned(mu))
        self.run_code(mu, COUNTDOWN, count=100)
        self.assertFalse(self.returned(mu))

    def test_count_and_timeout_stop_without_an_error(self):
        # unicorn can lose the stop of a timeout, so the endless code has a count too.
        for code, limits, finishes in ((COUNTDOWN, {"count": 100}, False),
                                       (COUNTDOWN, {"count": 1_000_000}, True),
                                       (COUNTDOWN, {"timeout": 60_000_000}, True),
                                       (ENDLESS, {"count": 1_000_000}, False),
                                       (ENDLESS, {"count": 1_000_000, "timeout": 1000}, False)):
            with self.subTest(code=code, limits=limits):
                mu = self.harness(RETURN)["mu"]
                self.run_code(mu, code, **limits)
                self.assertEqual(self.returned(mu), finishes)

    def test_the_control_word_decides_the_precision(self):
        for word, mantissa in ((None, 0xAAAAAB0000000000), (0x27F, 0xAAAAAAAAAAAAA800), (0x1332, 0xAAAAAAAAAAAAAAAB)):
            with self.subTest(word=word):
                mu = self.harness(RETURN)["mu"]
                mu.mem_write(DATA + 4, struct.pack("<i", 3))
                if word is not None:
                    mu.reg_write(x86_const.UC_X86_REG_FPCW, word)
                self.run_code(mu, THIRD)
                self.assertEqual(struct.unpack("<QH", mu.mem_read(DATA + 8, 10)), (mantissa, 0x3FFD))


if __name__ == "__main__":
    unittest.main()
