"""Tests of the launcher and client in bin/pe-emu, on small PE files built here, for x86 and x64.

They need the executable written by `python3 src/pe-emu/build.py`.
"""
import contextlib
import dataclasses
import errno
import importlib.machinery
import importlib.util
import io
import json
import math
import os
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
ROOT = Path(__file__).resolve().parents[2]
LAUNCHER = ROOT / 'bin' / 'pe-emu'


def load():
    loader = importlib.machinery.SourceFileLoader('pe_emu_client', str(LAUNCHER))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
    loader.exec_module(module)
    return module


pe = load()

TEXT, DATA, RELOC = 0x1000, 0x2000, 0x3000
BASE32, BASE64 = 0x400000, 0x140000000


def setUpModule():
    pe.executable()     # fails with the way to build it


def build(functions, x64=False, imports=(), relocs=(), export=None, dll='ext.dll'):
    """PE with one function per 0x40 bytes of .text, a page of .data and the imports asked for, all of dll. export is
    the name under which the first function is exported."""
    base = BASE64 if x64 else BASE32
    text = b''.join(bytes.fromhex(f.replace(' ', '')).ljust(0x40, b'\xcc') for f in functions).ljust(0x200, b'\xcc')
    data = bytearray(0x600)
    word = 8 if x64 else 4
    if imports:
        # Descriptor at +0x200, names at +0x300 and one slot per import at +0x400
        for i, name in enumerate(imports):
            struct.pack_into('<H', data, 0x300 + 0x20 * i, 0)
            data[0x302 + 0x20 * i:0x302 + 0x20 * i + len(name)] = name.encode()
            for table in (0x380, 0x400):
                data[table + word * i:table + word * (i + 1)] = (DATA + 0x300 + 0x20 * i).to_bytes(word, 'little')
        data[0x3F0:0x3F0 + len(dll)] = dll.encode()
        struct.pack_into('<5I', data, 0x200, DATA + 0x380, 0, 0, DATA + 0x3F0, DATA + 0x400)
    if export:
        # Directory at +0x500, then one function, one name and its ordinal
        struct.pack_into('<IIHHIIIIIII', data, 0x500, 0, 0, 0, 0, DATA + 0x540, 1, 1, 1,
                         DATA + 0x528, DATA + 0x52C, DATA + 0x530)
        struct.pack_into('<IIH', data, 0x528, TEXT, DATA + 0x550, 0)
        data[0x540:0x548] = b'made.exe'
        data[0x550:0x550 + len(export)] = export.encode()
    entries = [0x3000 | r for r in relocs] + [0] * (len(relocs) % 2)
    reloc = struct.pack(f'<II{len(entries)}H', TEXT, 8 + 2 * len(entries), *entries) if relocs else b''
    dirs = [(0, 0)] * 16
    dirs[0] = (DATA + 0x500, 0x100) if export else (0, 0)
    dirs[1] = (DATA + 0x200, 40) if imports else (0, 0)
    dirs[5] = (RELOC, len(reloc))
    parts = [(b'.text', TEXT, 0x1000, text, 0x60000020), (b'.data', DATA, 0x1000, bytes(data), 0xC0000040),
             (b'.reloc', RELOC, 0x1000, reloc.ljust(0x200, b'\0'), 0x42000040)]
    opt = struct.pack('<HBBIIIII', 0x20B if x64 else 0x10B, 14, 0, 0x200, 0x800, 0, TEXT, TEXT)
    opt += struct.pack('<Q', base) if x64 else struct.pack('<II', DATA, base)
    opt += struct.pack('<IIHHHHHHIIIIHH', 0x1000, 0x200, 6, 0, 0, 0, 6, 0, 0, 0x4000, 0x400, 0, 3, 0)
    opt += struct.pack('<QQQQII' if x64 else '<IIIIII', 0x100000, 0x1000, 0x100000, 0x1000, 0, 16)
    opt += b''.join(struct.pack('<II', *d) for d in dirs)
    head = b'MZ'.ljust(0x3C, b'\0') + struct.pack('<I', 0x40) + b'PE\0\0'
    head += struct.pack('<HHIIIHH', 0x8664 if x64 else 0x14C, len(parts), 0, 0, 0, len(opt), 0x2022 if x64 else 0x102) + opt
    at, body = 0x400, b''
    for name, va, size, raw, flags in parts:
        raw = raw.ljust(len(raw) + 0x1FF & ~0x1FF, b'\0')
        head += struct.pack('<8sIIIIIIHHI', name, size, va, len(raw), at, 0, 0, 0, 0, flags)
        at, body = at + len(raw), body + raw
    return head.ljust(0x400, b'\0') + body


class Case(unittest.TestCase):
    def folder(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        return Path(folder.name)

    def made(self, *functions, **kw):
        path = self.folder() / 'made.exe'
        path.write_bytes(build(functions, **kw))
        return path

    def emu(self, *functions, x64=False, imports=(), relocs=(), export=None, dll='ext.dll', **kw):
        path = self.made(*functions, x64=x64, imports=imports, relocs=relocs, export=export, dll=dll)
        emu = pe.Emu(str(path), **kw)
        self.addCleanup(getattr(emu, 'close', lambda: None))
        self.f = [emu.base + TEXT + 0x40 * i for i in range(len(functions))]
        return emu

    def script(self, *lines, name='script.py'):
        path = self.folder() / name
        path.write_text('\n'.join(lines) + '\n', encoding='utf-8')
        return path

    def tool(self, *args, launcher=None, encoding='utf-8'):
        command = [sys.executable, str(launcher or LAUNCHER), *map(str, args)]
        env = dict(os.environ, PYTHONIOENCODING=encoding, PYTHONDONTWRITEBYTECODE='1')
        return subprocess.run(command, capture_output=True, text=True, encoding=encoding, timeout=120, env=env)

    def run_tool(self, *args):
        done = self.tool(*args)
        self.assertEqual(done.stderr, '')
        return done.returncode, done.stdout


class CallTest(Case):
    def test_x86_conventions(self):
        emu = self.emu('8b442404 2b442408 c3',              # cdecl a - b
                       '8b442404 2b442408 c20800',          # stdcall a - b
                       '8b01 03442404 c20400',              # thiscall [this] + a
                       '29d0 29c8 2b442404 c20400',         # borland a - b - c - d
                       '89c8 29d0 2b442404 c20400')         # fastcall a - b - c
        self.assertEqual(emu.call(self.f[0], 9, 4), 5)
        self.assertEqual(emu.call(self.f[1], 9, 4), 5)
        obj = emu.alloc(8)
        emu.write(obj, 'i32', 30)
        self.assertEqual(emu.call(self.f[2], 12, this=obj), 42)
        self.assertEqual(emu.call(self.f[3], 100, 20, 3, 7, conv='borland'), 70)
        self.assertEqual(emu.call(self.f[4], 100, 20, 3, conv='fastcall'), 77)

    def test_x64_arguments_and_float_result(self):
        emu = self.emu('4889c8 4829d0 4c29c0 4c29c8 482b442428 c3',      # five integers
                       'f30f58c1 c3', 'f20f59c1 c3', x64=True)             # addss, mulsd
        self.assertEqual(emu.call(self.f[0], 100, 1, 2, 3, 4), 90)
        self.assertEqual(emu.call(self.f[1], 1.5, pe.F32(2.25), ret='f32'), 3.75)
        self.assertEqual(emu.call(self.f[2], pe.F64(0.1), pe.F64(3.0), ret='f64'), 0.1 * 3.0)

    def test_x86_float_result_and_mixed_arguments(self):
        emu = self.emu('d9442404 dc442408 da4c2410 c3')     # (float a + double b) * int c
        self.assertEqual(emu.call(self.f[0], 0.5, pe.F64(0.25), 8, ret='f64'), 6.0)

    def test_wrong_convention_is_reported(self):
        emu = self.emu('c3', '53 bb01000000 58 c3')
        with self.assertRaisesRegex(pe.Fault, 'register it must preserve'):
            emu.call(self.f[1])

    def test_relocated_image(self):
        code = 'a1 00204000 c3'                             # mov eax, [0x402000]
        emu = self.emu(code, relocs=(1,), base=0x10000000)
        emu.write(emu.base + DATA, 'u32', 77)
        self.assertEqual(emu.base, 0x10000000)
        self.assertEqual(emu.call(self.f[0]), 77)


    def test_results_by_type(self):
        for x64, code in ((False, 'b8febad0ba ba00000080 c3'), (True, '48b8febad0ba00000080 c3')):
            emu = self.emu(code, x64=x64)
            for ret, want in (('bool', 0xFE), ('u8', 0xFE), ('i8', -2), ('u16', 0xBAFE), ('i16', 0xBAFE - 2 ** 16),
                              ('u32', 0xBAD0BAFE), ('i32', 0xBAD0BAFE - 2 ** 32), ('u64', 0x80000000BAD0BAFE),
                              ('i64', 0x80000000BAD0BAFE - 2 ** 64), ('int', 0x80000000BAD0BAFE if x64 else 0xBAD0BAFE)):
                with self.subTest(ret, x64=x64):
                    self.assertEqual(emu.call(self.f[0], ret=ret), want)
                    self.assertEqual(emu.calls(self.f[0], [(), ()], ret=ret), [want, want])
                    self.assertEqual(emu.compare(self.f[0], lambda: want, [()], ret=ret), (1, 0.0, None))
            with self.assertRaisesRegex(ValueError, 'ret is not int, bool, i8 to i64'):
                emu.call(self.f[0], ret='void')


class ProcessorStateTest(Case):
    def test_exception_frame_through_fs(self):
        # push -1, push handler, push fs:[0], mov fs:[0] = esp, read it back, unlink
        emu = self.emu('6aff 6811111111 64ff3500000000 64892500000000 64a100000000 29e0'
                       '648f0500000000 83c408 c3')
        self.assertEqual(emu.call(self.f[0]), 0)
        self.assertEqual(emu.read(emu.teb, 'u32'), 0xFFFFFFFF)

    def test_thread_block_through_gs(self):
        emu = self.emu('65488b042530000000 c3', x64=True)   # NtCurrentTeb
        self.assertEqual(emu.call(self.f[0]), emu.teb)

    def test_x87_precision(self):
        # 1/3 after saving and loading the control word, as a float to integer conversion does
        code = '83ec04 d93c24 d92c24 d9e8 db442408 def9 83c404 c3'
        for word, digits in ((0x027F, struct.unpack('<d', struct.pack('<d', 1 / 3))[0]),
                             (0x007F, struct.unpack('<f', struct.pack('<f', 1 / 3))[0])):
            with self.subTest(hex(word)):
                self.assertEqual(self.emu(code, fpcw=word).call(self.f[0], 3, ret='f64'), digits)


class ReplaceTest(Case):
    ONE_THEN_CALL = 'e83b000000 40 c3', 'b801000000 c3'     # f0 = f1() + 1

    def test_patch_after_the_code_ran(self):
        emu = self.emu(*self.ONE_THEN_CALL)
        self.assertEqual(emu.call(self.f[0]), 2)
        emu.patch(self.f[1], bytes.fromhex('b809000000c3'))
        self.assertEqual(emu.call(self.f[0]), 10)

    def test_stub_and_handler(self):
        for x64 in (False, True):
            with self.subTest(x64=x64):
                call = 'ffc0' if x64 else '40'
                emu = self.emu(f'4883ec28 e837000000 {call} 4883c428 c3' if x64 else self.ONE_THEN_CALL[0],
                               self.ONE_THEN_CALL[1], x64=x64)
                emu.stub(self.f[1], 40)
                self.assertEqual(emu.call(self.f[0]) & 0xFFFFFFFF, 41)
                self.assertEqual(emu.call(self.f[0]) & 0xFFFFFFFF, 41)
                self.assertEqual(emu.stub_calls(self.f[1]), 2)

    def test_handler_pops_what_the_function_pops(self):
        emu = self.emu('6a05 6a07 e837000000 c3', '8b442404 c20800')
        emu.on(self.f[1], lambda e, a: a.int(0) * 10 + a.int(1))
        self.assertEqual(emu.call(self.f[0]), 75)

    def test_imports(self):
        for x64, call in ((False, 'ff1500244000 c3'), (True, '4883ec28 ff15f6130000 4883c428 c3')):
            with self.subTest(x64=x64):
                emu = self.emu(call, x64=x64, imports=('Magic',))
                with self.assertRaisesRegex(pe.Fault, r'import ext\.dll!Magic was called from'):
                    emu.call(self.f[0])
                emu.on('ext.dll!Magic@0', lambda e, a: 1234)
                self.assertEqual(emu.call(self.f[0]) & 0xFFFFFFFF, 1234)


    def test_code_that_writes_over_what_is_read_only(self):
        emu = self.emu('8b442404 c70007000000 c3', 'b801000000 c3')     # *a = 7
        constant = emu.base + RELOC + 0x800
        for at in (constant, self.f[1] + 1):
            with self.assertRaisesRegex(pe.Fault, 'write of 4 bytes .* which is read-only'):
                emu.call(self.f[0], at)
        emu.unlock(self.f[1], 8)
        self.assertEqual(emu.call(self.f[1]), 1)
        emu.call(self.f[0], self.f[1] + 1)
        self.assertEqual(emu.call(self.f[1]), 7)
        with self.assertRaisesRegex(pe.Fault, 'read-only'):
            emu.call(self.f[0], constant)
        with self.assertRaisesRegex(ValueError, 'not all in the image'):
            emu.unlock(emu.heap, 8)


    def test_a_built_in_function_instead_of_another(self):
        for x64, call in ((False, 'ff742404 e837000000 59 c3'), (True, '4883ec28 e837000000 4883c428 c3')):
            with self.subTest(x64=x64):
                emu = self.emu(call, '0f0b c3', x64=x64)        # ud2, as a function that was never set up
                text = emu.data(b'four\0')
                with self.assertRaises(pe.Fault):
                    emu.call(self.f[0], text)
                emu.on(self.f[1], 'strlen')
                self.assertEqual(emu.call(self.f[0], text), 4)
                with self.assertRaisesRegex(ValueError, 'no built-in function called nothing'):
                    emu.on(self.f[1], 'nothing')


class FaultTest(Case):
    def test_missing_field_is_named(self):
        emu = self.emu('8b442404 8b8888010000 8b4110 c3')   # [[obj + 0x188] + 0x10]
        obj = emu.alloc(0x200, 'player')
        with self.assertRaises(pe.Fault) as caught:
            emu.call(self.f[0], obj)
        self.assertIn('read of 4 bytes at 0x10', str(caught.exception))
        self.assertIn('loaded from [player+0x188]', str(caught.exception))

    def test_missing_global_is_named_on_x64(self):
        # The nop keeps the load away from the fault, since its operand counts from the next instruction
        emu = self.emu('488b05f90f0000 90 8b4008 c3', x64=True, names={BASE64 + DATA: 'g_world'})
        with self.assertRaisesRegex(pe.Fault, r'loaded from \[0x140002000 g_world\+0x0\]'):
            emu.call(self.f[0])

    def test_endless_loop_stops(self):
        emu = self.emu('ebfe', 'b801000000 c3')
        with self.assertRaisesRegex(pe.Fault, 'no return after 0.2 s'):
            emu.call(self.f[0], limit=0.2)
        for limit in (math.nan, math.inf, -1):
            with self.subTest(limit), self.assertRaisesRegex(ValueError, 'nan|inf|not a number of seconds'):
                emu.call(self.f[1], limit=limit)
        self.assertEqual(emu.call(self.f[1]), 1)


class StateTest(Case):
    ADD = '8b442404 d94010 d80500204000 d95810 c3'          # obj->f10 += [0x402000]

    def test_changes_reads_and_restore(self):
        emu = self.emu(self.ADD)
        obj = emu.alloc(0x20, 'obj')
        emu.write(BASE32 + DATA, 'f32', 0.5)
        emu.call(self.f[0], emu.alloc(0x20))        # the hook below comes after the code ran once
        start, reads = emu.snapshot(), []
        emu.call(self.f[0], obj, reads=reads)
        self.assertEqual([(a, struct.unpack('<f', new)[0]) for a, _, new in emu.changes(start)], [(obj + 0x10, 0.5)])
        self.assertEqual(reads, [(obj + 0x10, 4)])
        emu.restore(start)
        self.assertEqual(emu.changes(start), [])

    def test_compare_finds_the_first_difference(self):
        emu = self.emu('d9442404 dcc8 c3')                  # x * x
        cases = [(pe.F32(v),) for v in (0.0, 1.0, 3.0, 4.0)]
        self.assertEqual(emu.compare(self.f[0], lambda x: x * x, cases, ret='f64'), (4, 0.0, None))
        n, worst, first = emu.compare(self.f[0], lambda x: x * x if x < 3 else x * x + 1, cases, ret='f64')
        self.assertEqual((n, first), (4, ((3.0,), 9.0, 10.0)))
        self.assertTrue(math.isclose(worst, 0.1))


class CLibraryTest(Case):
    def crt(self, emu, name, *args, **kw):
        args = [emu.data(v + b'\0') if isinstance(v, bytes) else v for v in args]
        return emu.call(emu.callback(name), *args, **kw)

    def test_values(self):
        for x64 in (False, True):
            emu = self.emu('c3', x64=x64)
            for name, args, want in (('strlen', (b'four',), 4), ('strcmp', (b'ab', b'b'), -1), ('strcmp', (b'\xe9', b'z'), 1),
                                     ('strncmp', (b'abX', b'abY', 2), 0), ('stricmp', (b'AbC', b'aBc'), 0),
                                     ('strnicmp', (b'ABx', b'abY', 3), -1), ('toupper', (0x61,), 0x41), ('tolower', (0x5A,), 0x7A),
                                     ('isalnum', (0x5F,), 0), ('isdigit', (0x35,), 1), ('atoi', (b'\t-12x',), -12), ('atoi', (b'x',), 0)):
                with self.subTest(name, x64=x64):
                    got = self.crt(emu, name, *args) & 0xFFFFFFFF
                    if name.startswith('is'):       # the C standard only says that true is not zero
                        got = int(got != 0)
                    self.assertEqual(got, want & 0xFFFFFFFF)
            self.assertEqual(self.crt(emu, 'atof', b' 1.25e3z', ret='f64'), 1250.0)
            self.assertEqual(self.crt(emu, 'strchr', b'abc', 0x7A), 0)

    def test_text(self):
        for x64 in (False, True):
            emu = self.emu('c3', x64=x64)
            for name, args, want in (('strchr', (b'a/b/c', 0x2F), b'/b/c\0'), ('strrchr', (b'a/b/c', 0x2F), b'/c\0'),
                                     ('strchr', (b'abc', 0), b'\0'), ('strstr', (b'hello', b'l'), b'llo\0'),
                                     ('strcpy', (b'######', b'abc'), b'abc\0##'), ('strcat', (b'ab\0###', b'cd'), b'abcd\0#'),
                                     ('strncpy', (b'######', b'abc', 5), b'abc\0\0#'), ('memset', (b'######', 0x141, 2), b'AA####')):
                with self.subTest(name, x64=x64):
                    self.assertEqual(emu.load(self.crt(emu, name, *args), len(want)), want)

    def test_printf(self):
        text, want = b'%s %03d %.*f %c%% %I64d', b'hp 007 1.50 !% -2'
        for x64 in (False, True):
            emu = self.emu('c3', x64=x64)
            wide = (-2,) if x64 else (0xFFFFFFFE, 0xFFFFFFFF)
            # snprintf is the one of C99, which always ends the text, and _snprintf the one of the older runtimes
            for name, room, size, written in (('sprintf', (), len(want), want + b'\0'),
                                              ('snprintf', (40,), len(want), want + b'\0'),
                                              ('snprintf', (4,), len(want), want[:3] + b'\0'),
                                              ('_snprintf', (4,), -1, want[:4])):
                with self.subTest(name, x64=x64, room=room):
                    out = emu.data(b'#' * 40)
                    got = self.crt(emu, name, out, *room, text, b'hp', 7, 2, pe.F64(1.5), 0x21, *wide)
                    self.assertEqual(got & 0xFFFFFFFF, size & 0xFFFFFFFF)
                    self.assertEqual(emu.load(out, 20), written.ljust(20, b'#'))

    def test_printf_arguments_in_registers(self):
        # sprintf(buf, format, 7) from the code of the image, which leaves its register arguments out of the stack
        emu = self.emu('4883ec28 41b807000000 ff15f0130000 4883c428 c3', x64=True, imports=('sprintf',),
                       dll='msvcrt.dll')
        out = emu.alloc(16)
        self.assertEqual(emu.call(self.f[0], out, emu.data(b'<%d>\0')) & 0xFFFFFFFF, 3)
        self.assertEqual(emu.load(out, 4), b'<7>\0')
        self.assertEqual(self.crt(emu, 'sprintf', out, b'%.1f', pe.F64(2.5)) & 0xFFFFFFFF, 3)
        self.assertEqual(emu.load(out, 4), b'2.5\0')

    def test_restore_rewinds_rand_and_clears_new_blocks(self):
        emu = self.emu('c3')
        start = emu.snapshot()
        for _ in range(2):
            emu.restore(start)
            self.assertEqual([self.crt(emu, 'rand') for _ in range(3)], [41, 18467, 6334])
            # A block of calloc shows what the heap itself holds after a restore
            block = self.crt(emu, 'calloc', 1, 16)
            self.assertEqual(emu.read(block, 'u32', 4), (0,) * 4)
            emu.write(block, 'u32', 1, 2, 3, 4)

    def test_bad_pointer(self):
        with self.assertRaisesRegex(pe.Fault, 'bad pointer'):
            self.crt(self.emu('c3'), 'strlen', 0x10)


class CommandLineTest(Case):
    DOUBLE = 'd94108 dcc0 d9590c b807000000 c3'             # this->fC = 2 * this->f8, returns 7

    def test_call_prints_what_changed_and_what_was_read(self):
        code, out = self.run_tool('call', self.made(self.DOUBLE), '0x401000', '--alloc', 'obj=0x20', '--this', 'obj',
                                  '--set', 'obj+0x8=f32=1.5', '--reads')
        self.assertEqual((code, out.split()),
                         (0, 'returned 0x7 obj+0xc 0x0 -> 0x40400000 (0.0 -> 3.0) read obj+0x8:4'.split()))

    def test_call_reports_a_fault(self):
        code, out = self.run_tool('call', self.made(self.DOUBLE), '0x401000', '--this', '0')
        self.assertEqual(code, 1)
        self.assertIn('read of 4 bytes at 0x8', out)

    def test_run_gives_the_script_its_arguments(self):
        exe = self.made('8b442404 6bc003 c3')
        script = self.script('import sys', 'print(emu.call(0x401000, int(sys.argv[1])))')
        self.assertEqual(self.run_tool('run', exe, script, 14), (0, '42\n'))


class LimitTest(Case):
    LOOP = 'ebfe'

    def test_instructions_of_a_call_and_of_every_call(self):
        emu = self.emu(self.LOOP, max_instructions=300)
        with self.assertRaisesRegex(pe.Fault, r'after 300 instructions.*--max-instructions'):
            emu.call(self.f[0])
        with self.assertRaisesRegex(pe.Fault, 'after 50 instructions'):
            emu.call(self.f[0], instructions=50)
        with self.assertRaisesRegex(pe.Fault, 'after 70 instructions'):
            emu.calls(self.f[0], [[]], instructions=70)

    def test_seconds_of_every_call(self):
        emu = self.emu(self.LOOP, max_seconds=0.1)
        with self.assertRaisesRegex(pe.Fault, r'no return after 0\.1 s'):
            emu.call(self.f[0])

    def test_heap_and_memory(self):
        emu = self.emu('c3', heap=0x10000)
        with self.assertRaisesRegex(ValueError, '--heap'):
            emu.alloc(0x20000)
        self.assertEqual(emu.call(self.f[0]) >= 0, True)        # the session goes on
        with self.assertRaisesRegex(ValueError, '--max-memory'):
            self.emu('c3', max_memory=1)

    def test_a_snapshot_that_nobody_holds_is_forgotten(self):
        emu = self.emu('c3', heap=0x10000, max_memory=3)
        held = []
        with self.assertRaisesRegex(ValueError, '--max-memory'):
            for _ in range(500):
                held.append(emu.snapshot())
        count = len(held)
        del held
        for _ in range(3 * count):
            emu.restore(emu.snapshot())

        def save(e, a):
            for _ in range(3 * count):
                e.snapshot()

        emu.call(emu.callback(save))

    def test_a_state_only_works_in_the_emu_that_saved_it(self):
        emu, other = self.emu('c3'), self.emu('c3')
        mine, state = emu.snapshot(), other.snapshot()
        self.assertEqual(mine.id, state.id)
        for ask in (lambda: emu.restore(state), lambda: emu.changes(state), lambda: emu.calls(self.f[0], [()], restore=state),
                    lambda: emu.restore(state.id)):
            with self.assertRaisesRegex(ValueError, 'not a state that this Emu saved'):
                ask()
        emu.restore(mine)


class CallsTest(Case):
    def test_one_request_with_every_case(self):
        emu = self.emu('8b442404 2b442408 c3')
        sent = []
        send = emu._send
        emu._send = lambda line: (sent.append(json.loads(line)['op']), send(line))
        self.assertEqual(emu.calls(self.f[0], ((a, 1) for a in range(1, 2001))), list(range(2000)))
        self.assertEqual(sent, ['calls'])
        self.assertEqual(emu.compare(self.f[0], lambda a, b: a - b, [(9, 4), (7, 2)]), (2, 0.0, None))
        self.assertEqual(sent, ['calls', 'calls'])
        self.assertEqual(emu.calls(self.f[0], []), [])
        self.assertEqual(emu.compare(self.f[0], lambda: 0, []), (0, 0.0, None))

    def test_cases_that_do_not_fit_in_one_request(self):
        emu = self.emu('8b442404 8b00 c3')                  # *a
        good, sent, send = emu.data(struct.pack('<I', 5)), [], emu._send
        emu._send = lambda line: (sent.append(len(json.loads(line)['cases'])), send(line))
        with mock.patch.object(pe, 'CASES', 3):
            self.assertEqual(emu.calls(self.f[0], [(good,)] * 7), [5] * 7)
            self.assertEqual(sent, [3, 3, 1])
            with self.assertRaises(pe.Fault) as caught:
                emu.calls(self.f[0], [(good,)] * 4 + [(0x10,), (good,)])
        self.assertEqual((caught.exception.case, caught.exception.values), (4, [5] * 4))
        self.assertIn('in case 4, (16,)', str(caught.exception))
        self.assertEqual(sent, [3, 3, 1, 3, 3])
        # More values than a request takes
        del sent[:]
        self.assertEqual(emu.calls(self.f[0], [(good,) * 40] * 10000), [5] * 10000)
        self.assertEqual(sent, [5461, 4539])
        with mock.patch.object(pe, 'CASES', 3):
            self.assertEqual(emu.calls(self.f[0], [(good,) * 100] * 2), [5] * 2)
            self.assertEqual(emu.calls(self.f[0], []), [])

    def test_method_float_results_and_restore(self):
        # this->f8 += a, returns this->f8
        emu = self.emu('d94108 d8442404 d95108 c20400')
        obj = emu.alloc(16)
        start = emu.snapshot()
        self.assertEqual(emu.calls(self.f[0], [(1.0,), (2.0,)], this=obj, ret='f32'), [1.0, 3.0])
        emu.restore(start)
        self.assertEqual(emu.calls(self.f[0], [(1.0,), (2.0,)], this=obj, ret='f32', restore=start), [1.0, 2.0])

    def test_a_fault_has_the_case_and_the_results_before_it(self):
        emu = self.emu('8b442404 8b00 c3')                  # *a
        good = emu.data(struct.pack('<I', 5))
        with self.assertRaises(pe.Fault) as caught:
            emu.calls(self.f[0], [(good,), (good,), (0x10,), (good,)])
        self.assertEqual((caught.exception.case, caught.exception.values), (2, [5, 5]))
        self.assertIn('read of 4 bytes at 0x10', str(caught.exception))
        self.assertIn('in case 2, (16,)', str(caught.exception))
        self.assertEqual(emu.calls(self.f[0], [(good,)]), [5])

    def test_so_does_the_error_of_a_call_that_cannot_be_made(self):
        emu = self.emu('c3')
        double = emu.callback(lambda e, a: 2 * a.int(0))
        with mock.patch.object(pe, 'CASES', 2):
            for case, message in ((1 << 31, r'0x100000000 doesn.t fit in a result of 32 bits'), (1 << 32, 'as i64')):
                with self.subTest(case), self.assertRaisesRegex(ValueError, message) as caught:
                    emu.calls(double, [(1,), (2,), (3,), (case,), (5,)])
                self.assertEqual((caught.exception.case, caught.exception.values), (3, [2, 4, 6]))
                self.assertIn(f'in case 3, ({case},)', str(caught.exception))

    def test_and_so_does_the_exception_of_a_handler(self):
        @dataclasses.dataclass(frozen=True)
        class Frozen(Exception):
            text: str

        emu = self.emu('8b442404 8b00 c3')                  # *a

        def handler(e, a):
            n = a.int(0)
            if n == 1:
                raise KeyError('mine')
            if n == 2:
                return 1 << 70
            if n == 3:
                return e.call(self.f[0], 0x10)
            if n == 4:
                return e.calls(double, [(8,)])      # refused, since a handler is running
            if n == 5:
                raise Frozen('mine')
            return 2 * n

        double = emu.callback(handler)
        for bad, kind, message in ((1, KeyError, 'mine'), (2, OverflowError, ''), (3, pe.Fault, 'read of 4 bytes at 0x10'),
                                   (4, ValueError, 'while a handler'), (5, Frozen, 'mine')):
            with self.subTest(bad), mock.patch.object(pe, 'CASES', 2):
                with self.assertRaisesRegex(kind, message) as caught:
                    emu.calls(double, [(7,), (8,), (9,), (bad,), (10,)])
                if kind is not Frozen:
                    self.assertEqual((caught.exception.case, caught.exception.values), (3, [14, 16, 18]))
                    self.assertEqual(caught.exception.__notes__[-1], f'in case 3, ({bad},)')
        self.assertEqual(emu.calls(double, [(7,)]), [14])

    def test_handlers_answer_during_calls(self):
        emu = self.emu('c3')
        double = emu.callback(lambda e, a: 2 * a.int(0))
        self.assertEqual(emu.calls(double, [(1,), (2,), (3,)]), [2, 4, 6])
        self.assertEqual(emu.compare(double, lambda x: 2 * x, [(4,), (5,)]), (2, 0.0, None))

    def test_compare_with_trace_or_reads_calls_one_by_one(self):
        emu = self.emu('8b442404 c3')
        reads = []
        self.assertEqual(emu.compare(self.f[0], lambda x: x, [(1,), (2,)], reads=reads), (2, 0.0, None))
        trace = []
        self.assertEqual(emu.compare(self.f[0], lambda x: x + 1, [(1,)], trace=trace), (1, 0.5, ((1,), 1, 2)))

    def test_compare_takes_not_a_number_on_both_sides(self):
        emu = self.emu('d9442404 c3')
        self.assertEqual(emu.compare(self.f[0], lambda x: x, [(math.nan,), (math.inf,)], ret='f32'), (2, 0.0, None))

    def test_compare_of_a_number_with_something_else(self):
        emu = self.emu('d9442404 c3')
        for got, want in ((math.nan, 1.0), (1.0, math.nan), (math.inf, 1.0), (1.0, math.inf), (math.inf, -math.inf)):
            with self.subTest(got=got, want=want):
                count, worst, first = emu.compare(self.f[0], lambda x: want if x == got or x != x else x,
                                                  [(2.0,), (got,), (3.0,)], ret='f32')
                self.assertEqual((count, worst), (3, math.inf))
                self.assertEqual(str(first), str(((got,), got, want)))


class ArgumentTest(Case):
    def test_i64_takes_two_slots_and_no_register(self):
        emu = self.emu('8b442404 8b542408 c3',              # edx:eax = the first stacked i64
                       '89c8 03442404 8b542408 c20800')     # this->low + low, high of the i64
        big = 0x1122334455667788
        self.assertEqual(emu.call(self.f[0], pe.I64(big), ret='i64'), big)
        self.assertEqual(emu.call(self.f[0], pe.I64(-2), ret='i64'), -2)
        self.assertEqual(emu.call(self.f[0], pe.I64(-2), ret='u64'), 2 ** 64 - 2)
        self.assertEqual(emu.call(self.f[0], pe.I64(7), ret='i64'), 7)
        self.assertEqual(emu.call(self.f[1], pe.I64(5 << 32 | 1), this=2, ret='i64'), 5 << 32 | 3)
        self.assertEqual(emu.call(self.f[1], pe.I64(1), ret='i64', conv='fastcall', this=4), 5)
        self.assertEqual(emu.calls(self.f[0], [(pe.I64(big),)], ret='i64'), [big])
        with self.assertRaisesRegex(ValueError, 'i64'):
            emu.call(self.f[0], big)

    def test_negative_integers_and_x64_values(self):
        emu = self.emu('4889c8 c3', x64=True)               # mov rax, rcx
        self.assertEqual(emu.call(self.f[0], -1), 2 ** 64 - 1)
        self.assertEqual(emu.call(self.f[0], pe.I64(3)), 3)
        self.assertEqual(emu.call(self.f[0], True), 1)
        self.assertEqual(emu.call(self.f[0], this=-1), 2 ** 64 - 1)
        self.assertEqual(emu.call(self.f[0], 2 ** 64 - 1), 2 ** 64 - 1)
        self.assertEqual(emu.call(self.f[0], -2 ** 63), 2 ** 63)

    def test_an_argument_that_cannot_be_one_runs_nothing(self):
        emu = self.emu('4889c8 c3', x64=True)
        ran = []
        target = emu.callback(lambda e, a: ran.append(a.int(0)))
        for value, error, message in ((2 ** 64, OverflowError, '0x10000000000000000 .*64 bits'),
                                      (-2 ** 63 - 1, OverflowError, '64 bits'), ('text', TypeError, 'str')):
            for ask in (lambda: emu.call(target, value), lambda: emu.call(target, this=value),
                        lambda: emu.calls(target, [(1,), (value,)]), lambda: emu.calls(target, [(1,)], this=value)):
                with self.subTest(value), self.assertRaisesRegex(error, message):
                    ask()
        with self.assertRaises(TypeError):
            emu.call(target, this=2.5)
        self.assertEqual((ran, emu.call(self.f[0], 2)), ([], 2))

    def test_integers_of_other_libraries(self):
        class Number:
            def __init__(self, value):
                self.value = value

            def __index__(self):
                return self.value

        emu = self.emu('4889c8 c3', x64=True)
        block = emu.alloc(Number(8), 'block', align=Number(16))
        emu.write(Number(block), 'u32', Number(7))
        self.assertEqual(emu.read(Number(block), 'u32'), 7)
        self.assertEqual(emu.call(Number(self.f[0]), Number(-2), ret='i64', instructions=Number(5)), -2)
        self.assertEqual(emu.call(emu.callback(lambda e, a: Number(9))), 9)
        # What can't be sent is refused here, and the server goes on
        for size in (object(), 1.5j, {1}):
            with self.assertRaises(TypeError):
                emu.alloc(size)
        self.assertEqual(emu.call(self.f[0], 3), 3)


class HandlerTest(Case):
    def test_arguments_by_position(self):
        for x64 in (False, True):
            with self.subTest(x64=x64):
                emu = self.emu('c3', x64=x64)
                seen = []

                def take(e, a):
                    seen.append((a.int(0), a.f32(1), a.int(2), a.text(3), a.int(4), a.int(5)))

                long = b'x' * 700
                target = emu.callback(take)
                self.assertEqual(emu.call(target, 11, 2.5, 33, emu.data(long + b'\0'), 55, 66), 0)
                self.assertEqual(seen, [(11, 2.5, 33, long.decode(), 55, 66)])

    def test_doubles_and_this(self):
        for x64 in (False, True):
            with self.subTest(x64=x64):
                emu = self.emu('c3', x64=x64)
                seen = []
                target = emu.callback(lambda e, a: seen.append((a.f64(0), a.f64(1))))
                emu.call(target, pe.F64(0.1), pe.F64(0.2))
                mixed = emu.callback(lambda e, a: seen.append((a.this, a.int(0 if not x64 else 1), a.f64(1, 1) if not x64 else 0)))
                emu.call(mixed, 7, pe.F64(1.5), this=9)
                self.assertEqual(seen, [(0.1, 0.2), (9, 7, 0 if x64 else 1.5)])

    def test_the_arguments_that_follow(self):
        for x64 in (False, True):
            with self.subTest(x64=x64):
                emu = self.emu('c3', x64=x64)
                add = emu.callback(lambda e, a: sum(e.read(a.rest(1), e.word, a.int(0))))
                self.assertEqual(emu.call(add, 5, 1, 2, 3, 4, 5) & 0xFFFFFFFF, 15)

    def test_kinds_of_results(self):
        for x64 in (False, True):
            with self.subTest(x64=x64):
                emu = self.emu('c3', x64=x64)
                for ret, result, want in (('int', -1, 2 ** (64 if x64 else 32) - 1), ('int', None, 0), ('f32', 2, 2.0),
                                          ('f32', 1.5, 1.5), ('f64', 0.1, 0.1), ('i64', 3 << 40, 3 << 40), ('i16', -3, -3),
                                          ('bool', True, 1), ('u64', -3, 2 ** 64 - 3), ('u8', 255, 255)):
                    target = emu.callback(lambda e, a: result, ret=ret)
                    self.assertEqual(emu.call(target, ret=ret), want, (ret, result))
                negative = emu.callback(lambda e, a: -0.0, ret='f64')
                self.assertEqual(math.copysign(1, emu.call(negative, ret='f64')), -1)
                emu.stub(self.f[0], 2.5, ret='f32')
                self.assertEqual(emu.call(self.f[0], ret='f32'), 2.5)
                emu.stub(self.f[0], 0.1, ret='f64')
                self.assertEqual(emu.call(self.f[0], ret='f64'), 0.1)

    def test_a_handler_uses_the_emulator(self):
        emu = self.emu('c3')
        out = emu.alloc(8, 'out')

        def fill(e, a):
            state = e.snapshot()
            e.write(out, 'u32', 5)
            e.ptr_write(out + 4, out)
            self.assertEqual((e.where(out + 4), len(e.changes(state))), ('out+0x4', 2))
            return e.read(out, 'u32')

        self.assertEqual(emu.call(emu.callback(fill)), 5)
        self.assertEqual(emu.read(out + 4, 'u32'), out)

    def test_compare_and_snapshot_inside_a_handler(self):
        emu = self.emu('8b442404 c3')

        def check(e, a):
            e.snapshot()
            return e.compare(self.f[0], lambda x: x, [(1,), (2,)])[0]

        self.assertEqual(emu.call(emu.callback(check)), 2)

    def test_pops_reaches_the_server(self):
        emu = self.emu('c3', 'c20800')
        for replace in (lambda: emu.callback(lambda e, a: 0, pops=4),
                        lambda: emu.on(self.f[0], lambda e, a: 0, pops=4) or self.f[0],
                        lambda: emu.stub(self.f[1], 0, pops=4) or self.f[1]):
            with self.assertRaisesRegex(pe.Fault, 'left the stack'):
                emu.call(replace(), 1, 2)

    def test_what_a_built_in_function_pops(self):
        # Calls a pointer with one argument and returns how many bytes of it are still on the stack
        emu = self.emu('8b442404 8b4c2408 53 89e3 51 ffd0 29e3 89d8 01c4 5b c3')
        text = emu.data(b'four\0')
        for name, pops, left in (('strlen', None, 4), ('strlen', 4, 0), ('lstrlenA', None, 0), ('lstrlenA', 0, 4)):
            with self.subTest(name, pops=pops):
                self.assertEqual(emu.call(self.f[0], emu.callback(name, pops=pops), text), left)
        self.assertEqual(emu.call(self.f[0], emu.callback(lambda e, a: 0), text), 4)

    def test_on_gives_the_kind_of_the_result(self):
        emu = self.emu('c3', imports=('Magic',))
        emu.on(self.f[0], lambda e, a: 2.5, ret='f64')
        self.assertEqual(emu.call(self.f[0], ret='f64'), 2.5)

    def test_a_string_at_the_end_of_the_memory(self):
        emu = self.emu('c3', heap=0x10000)
        end = emu.heap + 0x10000
        emu.write(end - 3, 'u8', 97, 98, 0)
        seen = []
        emu.call(emu.callback(lambda e, a: seen.append(a.text(0))), end - 3)
        self.assertEqual(seen, ['ab'])

    def test_an_exception_after_the_emu_was_closed(self):
        emu = self.emu('c3')

        def leave(e, a):
            e.close()
            raise KeyError('mine')

        with self.assertRaisesRegex(KeyError, 'mine'):
            emu.call(emu.callback(leave))
        other = self.emu('c3')
        with self.assertRaisesRegex(RuntimeError, 'server stopped'):
            other.call(other.callback(lambda e, a: e.close()))

    def test_x64_arguments_that_are_only_in_registers(self):
        # f0 moves its argument to xmm0, sets rdx and r8 and calls f1, which leaves the stack without them
        emu = self.emu('4883ec28 660f6ec1 ba07000000 41b808000000 e828000000 4883c428 c3', 'c3', x64=True)
        seen = []
        emu.on(self.f[1], lambda e, a: seen.append((a.f32(0), a.int(1), e.read(a.rest(1), 'u64', 2))))
        emu.call(self.f[0], 0x40200000)         # the bits of 2.5
        self.assertEqual(seen, [(2.5, 7, (7, 8))])

    def test_what_a_handler_cannot_ask_for(self):
        emu = self.emu('b801000000 c3')
        state = emu.snapshot()
        for ask in (lambda e: e.calls(self.f[0], [[]]), lambda e: e.restore(state)):
            target = emu.callback(lambda e, a: ask(e))
            with self.assertRaisesRegex(ValueError, 'handler'):
                emu.call(target)
        self.assertEqual(emu.call(self.f[0]), 1)

    def test_an_exception_reaches_the_caller_as_itself(self):
        emu = self.emu('b801000000 c3')
        for error in (KeyError('mine'), pe.Fault('mine'), SystemExit(3), KeyboardInterrupt()):
            with self.subTest(type(error).__name__):
                def fail(e, a, error=error):
                    raise error

                target = emu.callback(fail)
                with self.assertRaises(type(error)) as caught:
                    emu.call(target)
                self.assertIs(caught.exception, error)
                with self.assertRaises(type(error)):
                    emu.calls(target, [[]])
                self.assertEqual(emu.call(self.f[0]), 1)

    def test_a_result_of_the_wrong_kind_is_refused(self):
        emu = self.emu('b801000000 c3', 'c3')
        for result, ret, error, message in (('text', 'int', TypeError, 'str'), (2.9, 'int', TypeError, "2.9 .*ret='int'.*ret='f32'"),
                                            (1.0, 'bool', TypeError, "ret='bool'.*ret='f64'"), ('text', 'f32', struct.error, 'float'),
                                            (1 << 64, 'u64', OverflowError, "doesn't fit in 64 bits"),
                                            (1 << 32, 'int', ValueError, "doesn't fit in a result of 32 bits"),
                                            (256, 'u8', ValueError, "doesn't fit in a result of 8 bits")):
            for ask in (lambda: emu.call(emu.callback(lambda e, a: result, ret), ret=ret), lambda: emu.stub(self.f[1], result, ret)):
                with self.subTest(result, ret=ret), self.assertRaisesRegex(error, message):
                    ask()
        self.assertEqual((emu.call(self.f[0]), emu.read(self.f[1], 'u8')), (1, 0xC3))


class NestedTest(Case):
    def test_a_call_inside_a_handler(self):
        for x64 in (False, True):
            with self.subTest(x64=x64):
                emu = self.emu('4883ec28 e837000000 4883c428 c3' if x64 else 'e83b000000 c3', 'c3', x64=x64)
                triple = emu.callback(lambda e, a: 3 * a.int(0))
                emu.on(self.f[1], lambda e, a: e.call(triple, 14))
                self.assertEqual(emu.call(self.f[0]), 42)

    def test_levels(self):
        emu = self.emu('c3')

        def factorial(e, a):
            n = a.int(0)
            value = 1 if n <= 1 else n * e.call(target, n - 1)
            self.assertEqual(a.int(0), n)       # the inner call takes the stack below
            return value

        target = emu.callback(factorial)
        self.assertEqual(emu.call(target, 6), 720)
        with self.assertRaisesRegex((ValueError, pe.Fault), '16'):
            emu.call(target, 40)
        self.assertEqual(emu.call(target, 3), 6)

    def test_an_exception_through_two_levels(self):
        emu = self.emu('b801000000 c3')
        error = KeyError('deep')

        def fail(e, a):
            raise error

        inner = emu.callback(fail)
        outer = emu.callback(lambda e, a: e.call(inner))
        with self.assertRaises(KeyError) as caught:
            emu.call(outer)
        self.assertIs(caught.exception, error)
        self.assertEqual(emu.call(self.f[0]), 1)

    def test_a_handler_decides_about_an_inner_fault(self):
        emu = self.emu('8b442404 8b00 c3')

        def guard(e, a):
            try:
                return e.call(self.f[0], a.int(0))
            except pe.Fault:
                return 99

        self.assertEqual(emu.call(emu.callback(guard), 0x10), 99)

    def test_a_comparison_of_qsort_in_python(self):
        for x64 in (False, True):
            with self.subTest(x64=x64):
                emu = self.emu('c3', x64=x64)
                values = emu.data(struct.pack('<5i', 3, -1, 2, 5, 0))
                order = emu.callback(lambda e, a: e.read(a.int(0), 'i32') - e.read(a.int(1), 'i32'))
                emu.call(emu.callback('qsort'), values, 5, 4, order)
                self.assertEqual(emu.read(values, 'i32', 5), (-1, 0, 2, 3, 5))


class ApiTest(Case):
    def test_memory_and_names(self):
        emu = self.emu('c3', export='exported', base=None,
                       names={BASE32 + TEXT: 'given', BASE32 + DATA: 'a\tname', 0x20: 'low'})
        self.assertEqual((emu.x64, emu.ptr, emu.word, emu.base, emu.size), (False, 4, 'u32', BASE32, 0x4000))
        block = emu.data(b'abc')
        self.assertEqual(emu.load(block, 3), b'abc')
        self.assertEqual(emu.read(block, 'u8'), 97)
        self.assertEqual(emu.read(block, 'u8', 2), (97, 98))
        self.assertEqual(emu.where(emu.label(0x402100, 8, 'table') + 4), 'table+0x4')
        self.assertEqual(emu.where(emu.alloc(8, 'obj', align=0x100) & 0xFF), '0x0')
        self.assertEqual(emu.names, {BASE32 + TEXT: 'given', BASE32 + DATA: 'a name', 0x20: 'low'})
        self.assertEqual(emu.where(BASE32 + TEXT + 1), '0x401001 given+0x1')
        for i in range(50):
            emu.write(block + 0, 'u8', i)
        start = emu.snapshot()
        big = emu.data(bytes(400))
        emu.write(big, 'u32', *range(1, 101))
        emu.write(BASE32 + DATA, 'u32', *range(1, 101))
        with contextlib.redirect_stderr(io.StringIO()) as said:
            self.assertEqual(len(emu.changes(start)), 40)
            self.assertEqual(said.getvalue(), 'pe-emu: only 40 changes are listed, and there are more\n')
            first = emu.changes(start, limit=2)
            self.assertEqual((len(first), first[1]), (2, (BASE32 + DATA + 4, bytes(4), struct.pack('<I', 2))))
            said.seek(0)
            said.truncate()
            self.assertEqual(len(emu.changes(start, limit=100)), 100)      # the new block isn't in the snapshot
            self.assertEqual(said.getvalue(), '')
            block = emu.alloc(400_004)
            start = emu.snapshot()
            emu.patch(block, b'\1' * 400_004)
            self.assertEqual(len(emu.changes(start, limit=1 << 20)), 100_000)
            self.assertEqual(said.getvalue(), 'pe-emu: only 100000 changes are listed, and there are more\n')

    def test_names_that_repeat(self):
        emu = self.emu('c3', 'c3', export='exported', names={BASE32 + TEXT: 'same', BASE32 + TEXT + 0x40: 'same'})
        self.assertEqual(emu.names, {BASE32 + TEXT: 'same', BASE32 + TEXT + 0x40: 'same'})

    def test_a_name_in_place_of_an_address(self):
        # f0 calls f1
        inner, total = BASE32 + TEXT + 0x40, BASE32 + DATA
        emu = self.emu('e83b000000 40 c3', 'b807000000 c3', export='outer', names={inner: 'inner', total: 'g total'})
        self.assertEqual((emu.call('outer'), emu.calls('inner', [(), ()])), (8, [7, 7]))
        self.assertEqual(emu.compare('inner', lambda: 7, [()]), (1, 0.0, None))
        self.assertEqual(emu.call('0x401000'), 8)
        emu.write('g total', 'u32', 5, 6)
        self.assertEqual((emu.read('g total+4', 'u32'), emu.where('inner')), (6, '0x401040 inner+0x0'))
        self.assertEqual(emu.label('g total', 8, 'sum'), total)
        emu.on('inner', lambda e, a: 1)
        self.assertEqual(emu.call('outer'), 2)
        emu.stub('inner', 3)
        self.assertEqual((emu.call('outer'), emu.stub_calls('inner')), (4, 1))
        with self.assertRaisesRegex(ValueError, 'no address is called Outer, '):
            emu.call('Outer')

    def test_imports_by_name(self):
        emu = self.emu('c3', imports=('Magic', 'Other'))
        self.assertEqual(emu.import_names, {'ext.dll!Magic': BASE32 + DATA + 0x400, 'ext.dll!Other': BASE32 + DATA + 0x404})

    def test_trace_gets_each_function_once(self):
        # f0 calls f1 twice, which calls f2
        emu = self.emu('e83b000000 e836000000 c3', 'e83b000000 c3', 'c3')
        trace = [1]
        emu.call(self.f[0], trace=trace)
        emu.call(self.f[0], trace=trace)
        self.assertEqual(trace, [1, self.f[1], self.f[2]])

    def test_requests_that_cannot_be_done(self):
        emu = self.emu('b801000000 c3')
        for ask, message in ((lambda: emu.read(0x10, 'u32'), 'not all mapped'),
                             (lambda: emu.write(0x10, 'u8', 1), 'not all mapped'),
                             (lambda: emu.on('ext.dll!none', print), "doesn't import"),
                             (lambda: emu.callback('nothing'), 'no built-in'),
                             (lambda: emu.stub_calls(self.f[0]), 'no stub'),
                             (lambda: emu.call(self.f[0], conv='pascal'), 'conv')):
            with self.assertRaisesRegex(ValueError, message):
                ask()
        self.assertEqual(emu.call(self.f[0]), 1)

    def test_a_file_that_cannot_be_used(self):
        folder = self.folder()
        with self.assertRaisesRegex(ValueError, 'absent'):
            pe.Emu(folder / 'absent.exe')
        (folder / 'text.exe').write_bytes(b'not a program')
        with self.assertRaisesRegex(ValueError, 'PE'):
            pe.Emu(folder / 'text.exe')
        with self.assertRaisesRegex(RuntimeError, 'exit status 2'):
            pe.Emu(self.made('c3'), heap='plenty')

    def test_a_second_file(self):
        first = self.emu('b801000000 c3')
        one = self.f[0]
        second = self.emu('b802000000 c3', x64=True)
        self.assertEqual((first.call(one), second.call(self.f[0])), (1, 2))
        both = first.callback(lambda e, a: e.call(one) + second.call(self.f[0]))
        self.assertEqual(first.call(both), 3)


class ServerTest(Case):
    """The server process never outlives the client, and one that dies is an error."""

    def watch(self, pid):
        """Two functions on a process. One waits for it to end and tells whether it did, and the other gives the
        processor time that it used, in seconds."""
        if os.name == 'nt':
            import ctypes
            from ctypes import wintypes

            kernel = ctypes.WinDLL('kernel32')
            kernel.OpenProcess.restype = wintypes.HANDLE
            kernel.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
            kernel.GetProcessTimes.argtypes = [wintypes.HANDLE] + [ctypes.c_void_p] * 4
            kernel.CloseHandle.argtypes = [wintypes.HANDLE]
            handle = kernel.OpenProcess(0x00101000, False, pid)         # synchronize and query
            self.assertTrue(handle)
            self.addCleanup(kernel.CloseHandle, handle)

            def used():
                times = (ctypes.c_uint64 * 4)()
                kernel.GetProcessTimes(handle, *(ctypes.byref(times, 8 * i) for i in range(4)))
                return (times[2] + times[3]) / 1e7

            return (lambda: kernel.WaitForSingleObject(handle, 30000) == 0), used
        import select

        descriptor = os.pidfd_open(pid)
        self.addCleanup(os.close, descriptor)

        def used():
            fields = Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()
            return (int(fields[11]) + int(fields[12])) / os.sysconf('SC_CLK_TCK')

        return (lambda: bool(select.select([descriptor], [], [], 30)[0])), used

    def wait_until_busy(self, used):
        """Waits until a server is deep in a call that never returns, which its processor time shows."""
        start, deadline = used(), time.monotonic() + 60
        while used() - start < 0.3:
            self.assertLess(time.monotonic(), deadline, 'the server is not running the call')
            time.sleep(0.02)

    def test_a_server_that_dies(self):
        emu = self.emu('b801000000 c3')
        emu._process.kill()
        emu._process.wait()
        with self.assertRaisesRegex(RuntimeError, 'server stopped, exit status (1|-9)$'):
            emu.call(self.f[0])
        with self.assertRaisesRegex(RuntimeError, 'already stopped'):
            emu.call(self.f[0])

    def test_a_server_ended_by_ctrl_c_interrupts_the_client(self):
        emu = self.emu('b801000000 c3')
        if os.name == 'nt':
            import ctypes

            status = ctypes.c_uint(0xC000013A)      # what the console leaves in a process that it ends
            ctypes.windll.kernel32.TerminateProcess(int(emu._process._handle), status)
        else:
            emu._process.send_signal(signal.SIGINT)
        emu._process.wait()
        with self.assertRaises(KeyboardInterrupt):
            emu.call(self.f[0])

    def test_an_interrupted_request_stops_the_server(self):
        emu = self.emu('b801000000 c3')

        def interrupted():
            raise KeyboardInterrupt

        emu._receive, receive = interrupted, emu._receive
        with self.assertRaises(KeyboardInterrupt):
            emu.call(self.f[0])
        emu._receive = receive      # the reply that was on its way must not answer the next request
        with self.assertRaisesRegex(RuntimeError, 'already stopped'):
            emu.alloc(8)

    def test_a_server_that_dies_under_a_handler(self):
        emu = self.emu('c3')

        def kill(e, a):
            e._process.kill()
            e._process.wait()
            return e.read(e.teb, 'u32')

        with self.assertRaisesRegex(RuntimeError, 'server stopped'):
            emu.call(emu.callback(kill))
        other = self.emu('c3')

        def kill_and_return(e, a):
            e._process.kill()
            e._process.wait()

        with self.assertRaisesRegex(RuntimeError, 'server stopped'):
            other.call(other.callback(kill_and_return))

    def test_close_ends_the_server(self):
        emu = self.emu('c3')
        ended, _ = self.watch(emu._process.pid)
        emu.close()
        self.assertTrue(ended())

    def test_a_server_of_an_emu_that_nothing_holds_ends(self):
        emu = pe.Emu(self.made('c3'))
        ended, _ = self.watch(emu._process.pid)
        del emu
        self.assertTrue(ended())

    ENDLESS = 'emu.call(emu.base + 0x1000, limit=120, instructions=2**62)'

    def client(self, *lines, **options):
        """A script under run, which says the process of its server and waits before it goes on."""
        script = self.script('import os, sys', 'print(emu._process.pid, flush=True)', 'sys.stdin.readline()', *lines)
        child = subprocess.Popen([sys.executable, str(LAUNCHER), 'run', str(self.made('ebfe', 'c3')), str(script)],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                 **options)
        self.addCleanup(child.communicate, timeout=60)
        self.addCleanup(child.kill)
        server = self.watch(int(child.stdout.readline()))
        child.stdin.write('\n')
        child.stdin.flush()
        return child, server

    def test_the_server_ends_with_the_script(self):
        for lines, status in ((('pass',), 0), (('raise KeyError(1)',), 1), (('sys.exit(5)',), 5),
                              (('raise KeyboardInterrupt',), 130), (('os._exit(7)',), 7),
                              (('emu.call(emu.callback(lambda e, a: sys.exit(6)))',), 6)):
            with self.subTest(lines=lines):
                child, (ended, _) = self.client(*lines)
                self.assertEqual(child.wait(60), status, child.stderr.read())
                self.assertTrue(ended())

    def test_the_server_ends_with_a_client_killed_in_a_call(self):
        child, (ended, used) = self.client(self.ENDLESS)
        self.wait_until_busy(used)
        child.kill()
        self.assertTrue(ended())

    def test_the_server_ends_with_a_launcher_of_serve(self):
        # f0 calls the handler of f1 and then loops forever, so the server is in the call once it asked for it
        exe = self.made('e83b000000 ebfe', 'c3')
        command = [sys.executable, str(LAUNCHER), 'serve', str(exe), '--max-seconds', '120',
                   '--max-instructions', str(2 ** 62)]
        child = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.addCleanup(child.communicate, timeout=60)
        self.addCleanup(child.kill)
        self.assertIn(b'"protocol":1', child.stdout.readline())
        child.stdin.write(b'{"op":"on","target":4198464,"handler":0}\n{"op":"call","addr":4198400}\n')
        child.stdin.flush()
        self.assertEqual(child.stdout.readline(), b'{}\n')
        self.assertIn(b'"handler":0', child.stdout.readline())
        child.stdin.write(b'{"op":"return","value":0}\n')
        child.stdin.flush()
        child.kill()
        # The input stays open, and the output ends only when no process holds it, the server included
        child.wait(30)
        reader = threading.Thread(target=child.stdout.read, daemon=True)
        reader.start()
        reader.join(30)
        self.assertFalse(reader.is_alive(), 'the server outlived the launcher')

    def test_ctrl_c_during_a_call(self):
        if os.name == 'nt':
            # The event goes to the processes of a console, so the client gets one of its own
            startup = subprocess.STARTUPINFO()
            startup.dwFlags, startup.wShowWindow = subprocess.STARTF_USESHOWWINDOW, subprocess.SW_HIDE
            options = dict(creationflags=subprocess.CREATE_NEW_CONSOLE, startupinfo=startup)
        else:
            options = dict(start_new_session=True)
        child, (ended, used) = self.client(self.ENDLESS, **options)
        self.wait_until_busy(used)
        if os.name == 'nt':
            send = ('import ctypes, sys; k = ctypes.windll.kernel32; k.FreeConsole(); '
                    'assert k.AttachConsole(int(sys.argv[1])); k.SetConsoleCtrlHandler(None, True); '
                    'assert k.GenerateConsoleCtrlEvent(0, 0)')
            subprocess.run([sys.executable, '-c', send, str(child.pid)], check=True, timeout=60)
        else:
            os.killpg(child.pid, signal.SIGINT)
        self.assertEqual(child.wait(60), 130, child.stderr.read())
        self.assertTrue(ended())


class ScriptTest(Case):
    def fails(self, *lines, functions=('8b442404 8b00 c3',)):
        done = self.tool('run', self.made(*functions), self.script(*lines, name='check.py'))
        self.assertNotIn(str(LAUNCHER), done.stdout + done.stderr)
        self.assertNotIn('runpy', done.stderr)
        return done

    def test_an_unhandled_fault_says_the_line_of_the_script(self):
        done = self.fails('def read(at):', '    return emu.call(0x401000, at)', 'print("before")', 'read(0x10)')
        self.assertEqual((done.returncode, done.stderr), (1, ''))
        self.assertTrue(done.stdout.startswith('before\nfault read of 4 bytes at 0x10'), done.stdout)
        self.assertTrue(done.stdout.endswith('\n  at check.py:2  return emu.call(0x401000, at)\n'), done.stdout)
        self.assertNotIn('Traceback', done.stdout)

    def test_another_exception_shows_the_frames_of_the_script(self):
        done = self.fails('def read():', '    emu.read(0x10, "u32")', 'read()')
        self.assertEqual((done.returncode, done.stdout), (1, ''))
        self.assertIn('check.py", line 3, in <module>', done.stderr)
        self.assertIn('check.py", line 2, in read', done.stderr)
        self.assertEqual(done.stderr.count('File "'), 2, done.stderr)
        self.assertIn('ValueError: 0x1 bytes at 0x10 are not all mapped', done.stderr.replace('0x4 ', '0x1 '))

    def test_an_exception_of_a_handler_shows_its_line(self):
        done = self.fails('def answer(e, a):', '    return {}["absent"]', 'emu.call(emu.callback(answer))')
        self.assertEqual(done.returncode, 1)
        self.assertIn('line 3, in <module>', done.stderr)
        self.assertIn('line 2, in answer', done.stderr)
        self.assertEqual(done.stderr.count('File "'), 2, done.stderr)
        self.assertIn("KeyError: 'absent'", done.stderr)

    def test_a_script_that_does_not_compile(self):
        done = self.fails('print(')
        self.assertEqual(done.returncode, 1)
        self.assertIn('check.py", line 1', done.stderr)
        self.assertIn('SyntaxError', done.stderr)
        self.assertEqual(done.stderr.count('File "'), 1, done.stderr)

    def test_the_names_and_arguments_of_a_script(self):
        script = self.script('import sys', 'print(__name__, __file__ == sys.argv[0], sys.argv[1:])',
                             'print(*(n.__name__ for n in (Emu, F32, F64, I64, Fault)))', 'sys.exit(3)')
        done = self.tool('run', self.made('c3'), script, '--max-seconds', '1', '-h', 'a b', '')
        self.assertEqual((done.returncode, done.stderr), (3, ''))
        self.assertEqual(done.stdout, "__main__ True ['--max-seconds', '1', '-h', 'a b', '']\nEmu F32 F64 I64 Fault\n")

    def test_a_script_finds_the_modules_next_to_it(self):
        script = self.script('import sys', 'from pe_emu_neighbour import answer', 'print(answer, sys.path[0])')
        (script.parent / 'pe_emu_neighbour.py').write_text('answer = 42\n', encoding='utf-8')
        code, out = self.run_tool('run', self.made('c3'), script)
        self.assertEqual((code, out), (0, f'42 {script.parent.resolve()}\n'))
        # Not when python was told to look nowhere but in its own folders
        done = subprocess.run([sys.executable, '-I', str(LAUNCHER), 'run', str(self.made('c3')), str(script)],
                              capture_output=True, text=True, timeout=120)
        self.assertEqual((done.returncode, done.stdout), (1, ''))
        self.assertIn("No module named 'pe_emu_neighbour'", done.stderr)

    def test_a_console_that_lacks_a_character(self):
        script = self.script('print(chr(0x142))')
        done = self.tool('run', self.made('c3'), script, encoding='cp1252')
        self.assertEqual((done.returncode, done.stdout, done.stderr), (0, '\\u0142\n', ''))

    def test_options_before_and_after_the_file(self):
        exe = self.made('ebfe', 'a1 00204000 c3', relocs=(), export=None)
        names = self.folder() / 'names.txt'
        names.write_text('0x401000 spin\n', encoding='utf-8')
        script = self.script('try:', '    emu.call(emu.base + 0x1000)', 'except Fault as e:', '    print(e)',
                             'print(hex(emu.base))')
        for args in (('--max-instructions', '40', '--names', names, exe), (exe, '--max-instructions=40', f'--names={names}')):
            code, out = self.run_tool('run', '--base', '0x10000000', *args, script)
            self.assertEqual(code, 0)
            self.assertIn('after 40 instructions', out)
            self.assertIn('0x10000000', out)
        code, out = self.run_tool('run', exe, '--names', names, '--max-instructions', '40', script)
        self.assertIn('spin', out)
        sizes = self.script('print(emu.read(emu.alloc(4, "a"), "u32"))')
        self.assertEqual(self.tool('run', '--max-memory', '1', exe, sizes).returncode, 2)
        self.assertEqual(self.tool('run', '--heap', '0x10000', '--fpcw', '0x7f', '--max-seconds', '5', exe, sizes).stdout, '0\n')

    def test_names_after_two_dashes(self):
        exe, script = self.made('b807000000 c3'), self.script('import sys', 'print(emu.call(emu.base + 0x1000), sys.argv[1:])')
        folder = self.folder()
        shutil.copy(exe, folder / '--made.exe')
        shutil.copy(script, folder / '--script.py')
        for args, rest in ((('--', '--made.exe', '--script.py', '--', '-h'), ['--', '-h']),
                           (('--base=0x10000000', './--made.exe', '--', '--script.py', '1'), ['1']),
                           (('./--made.exe', './--script.py', '--'), ['--'])):
            with self.subTest(args=args):
                done = subprocess.run([sys.executable, str(LAUNCHER), 'run', *args], capture_output=True, text=True,
                                      timeout=120, cwd=folder)
                self.assertEqual((done.returncode, done.stdout, done.stderr), (0, f'7 {rest}\n', ''))
        for args in (('--',), ('--', str(exe))):
            self.assertIn('FILE and SCRIPT', self.tool('run', *args).stderr)

    def test_wrong_command_lines_of_run(self):
        exe, script = self.made('c3'), self.script('pass')
        for args, message in (((), 'FILE and SCRIPT'), ((exe,), 'FILE and SCRIPT'),
                              ((exe, script.with_name('absent.py')), 'no script'),
                              (('--nothing', '1', exe, script), '--nothing'),
                              (('--path', '1', exe, script), '--path'),
                              ((exe, '--max-seconds'), '--max-seconds'),
                              (('--max-seconds', 'soon', exe, script), 'soon'),
                              ((exe.with_name('absent.exe'), script), 'absent.exe')):
            with self.subTest(args=args):
                done = self.tool('run', *args)
                self.assertEqual((done.returncode, done.stdout), (2, ''))
                self.assertIn(message, done.stderr)
                self.assertNotIn('Traceback', done.stderr)

    def test_help(self):
        done = self.tool('--help')
        self.assertEqual(done.returncode, 0, done.stderr)
        for piece in ('pe-emu call FILE ADDR', 'pe-emu serve FILE', 'pe-emu run FILE SCRIPT', '--max-seconds', 'max_seconds='):
            self.assertIn(piece, done.stdout)
        code, out = self.run_tool('run', '--help')
        self.assertEqual(code, 0)
        self.assertIn('pe-emu run FILE SCRIPT', out)

    def written(self, *args, stdout, stderr=subprocess.PIPE, unbuffered=''):
        """Run the tool with another output."""
        return subprocess.run([sys.executable, str(LAUNCHER), *map(str, args)], stdout=stdout, stderr=stderr,
                              timeout=120, env={**os.environ, 'PYTHONUNBUFFERED': unbuffered})

    def unread(self, *args, stderr=True, unbuffered=''):
        """Run the tool with an output, and a stderr unless told otherwise, whose reader has stopped."""
        reader, writer = os.pipe()
        os.close(reader)
        self.addCleanup(os.close, writer)
        done = self.written(*args, stdout=writer, stderr=subprocess.PIPE if stderr else writer, unbuffered=unbuffered)
        return done.returncode, done.stderr

    def test_a_reader_that_stops_early_has_its_own_status(self):
        exe = self.made('c3')
        scripts = (('for i in range(100000):', '    print(i)'),
                   ('print(1)', 'exit(3)'),
                   ('import io, sys', 'print(1)', 'sys.stdout = io.StringIO()'),
                   ('import io, sys', 'sys.stdout = io.TextIOWrapper(sys.stdout.buffer)', 'print(1)'),
                   ('emu.on(emu.base + 0x1000, lambda e, a: print(1, flush=True))', 'emu.call(emu.base + 0x1000)'),

                   ('emu.call(8)',))
        runs = [('run', exe, self.script(*lines)) for lines in scripts]
        for args in (('--help',), ('run', '--help'), ('call', exe, '0x401000'), *runs):
            for unbuffered in ('', '1'):        # fails in the script, or when what is left is written
                with self.subTest(args=args, unbuffered=unbuffered):
                    self.assertEqual(self.unread(*args, unbuffered=unbuffered), (141, b''))
        thread = self.script('import threading', 'def work():', '    while True:', '        print(1, flush=True)',
                             'one = threading.Thread(target=work)', 'one.start()', 'work()')
        caught = self.script('import sys', 'try:', '    print(1, flush=True)', 'except BrokenPipeError:',
                             '    print("caught", file=sys.stderr)')
        for unbuffered in ('', '1'):
            self.assertEqual(self.unread('run', exe, thread, unbuffered=unbuffered)[0], 141)
            status, text = self.unread('run', exe, caught, unbuffered=unbuffered)
            self.assertEqual((status, text.split()), (141, [b'caught']))

    def test_the_failure_of_a_script_is_told_from_a_reader_that_stopped(self):
        exe = self.made('c3')
        script = self.script('import os', 'print(1)', 'end, pipe = os.pipe()', 'os.close(end)', 'os.write(pipe, b"x")')
        done = self.tool('run', exe, script)
        self.assertEqual((done.returncode, done.stdout), (1, '1\n'))
        self.assertIn('os.write(pipe, b"x")', done.stderr)
        status, text = self.unread('run', exe, script)      # its text comes also when the reader stopped
        self.assertEqual((status, text.decode().splitlines()), (141, done.stderr.splitlines()))
        self.assertEqual(self.unread('run', exe, script, stderr=False)[0], 141)
        status, text = self.unread('run', exe, self.script('import sys', 'print(1)', 'sys.exit("mine")'))
        self.assertEqual((status, text.split()), (1, [b'mine']))

    def test_an_output_that_fails_for_another_reason(self):
        exe, script = self.made('c3'), self.script('print(1)')
        for unbuffered in ('', '1'):
            with self.subTest(unbuffered=unbuffered), open(script) as only_read:
                done = self.written('run', exe, script, stdout=only_read, unbuffered=unbuffered)
                self.assertNotIn(done.returncode, (0, 141))
                self.assertIn(os.strerror(errno.EBADF), done.stderr.decode())

    def test_unbuffered_output_comes_at_once(self):
        exe, script = self.made('c3'), self.script('import os', 'print(1)', 'os._exit(0)')
        for unbuffered, text in (('', []), ('1', [b'1'])):
            done = self.written('run', exe, script, stdout=subprocess.PIPE, unbuffered=unbuffered)
            self.assertEqual((done.returncode, done.stdout.split()), (0, text))

    def test_a_script_that_puts_something_else_in_its_output(self):
        for line, text in (('sys.stdout.close()', '1\n'), ('sys.stdout = None', '1\n'),
                           ('sys.stdout.close(); sys.stdout = None', '1\n'),
                           ('sys.stdout = io.StringIO(); print(2)', '1\n'),
                           ('sys.stdout = io.TextIOWrapper(sys.stdout.buffer, "utf-8"); print(2)', '1\n2\n'),
                           ('sys.stdout = io.TextIOWrapper(sys.stdout.detach(), "utf-8"); print(2)', '1\n2\n')):
            for end, status, message in (('sys.exit(3)', 3, []), ('raise KeyError("mine")', 1, ["KeyError: 'mine'"])):
                with self.subTest(line=line, end=end):
                    script = self.script('import io, os, sys', 'print(1)', line, 'os.fstat(1)', end)
                    done = self.tool('run', self.made('c3'), script)
                    self.assertEqual((done.returncode, done.stdout), (status, text), done.stderr)
                    self.assertEqual(done.stderr.splitlines()[-1:], message)
                    self.assertNotIn('During handling', done.stderr)
            with self.subTest(line=line, end='a fault'):
                script = self.script('import io, sys', 'print(1)', line, 'emu.call(8)')
                done = self.tool('run', self.made('c3'), script)
                output = done.stdout + (done.stderr if 'close' in line else '')
                *before, fault, _, where = output.splitlines()
                self.assertEqual((done.returncode, before, fault[:6]), (1, text.split(), 'fault '))
                self.assertEqual(where, '  at script.py:4  emu.call(8)')

    def test_the_output_is_utf8_whatever_the_locale(self):
        # Without coercion and without the UTF-8 mode, the C locale gives ASCII on Linux, and a pipe on Windows gives
        # the ANSI code page
        env = {name: value for name, value in os.environ.items()
               if name not in ('PYTHONIOENCODING', 'LANG') and not name.startswith('LC_')}
        env |= {'LC_ALL': 'C', 'PYTHONCOERCECLOCALE': '0', 'PYTHONUTF8': '0'}
        script = self.script('import sys', 'print(chr(0x142))', 'print(chr(0x142), file=sys.stderr)')
        done = subprocess.run([sys.executable, str(LAUNCHER), 'run', str(self.made('c3')), str(script)],
                              capture_output=True, timeout=120, env=env)
        text = [chr(0x142).encode()]
        self.assertEqual((done.returncode, done.stdout.split(), done.stderr.split()), (0, text, text))

    def test_a_terminal_keeps_its_encoding(self):
        script = self.script('import sys', 'out = [sys.stdout.isatty(), sys.stdout.encoding, sys.stdout.errors]',
                             'exit(out != [True, sys.argv[1], "backslashreplace"])')
        command = [sys.executable, str(LAUNCHER), 'run', str(self.made('c3')), str(script)]
        env = {**os.environ, 'PYTHONIOENCODING': 'cp1252'}
        if os.name == 'nt':
            done = subprocess.run([*command, 'utf-8'], env=env, timeout=120, creationflags=subprocess.CREATE_NO_WINDOW)
        else:
            ours, terminal = os.openpty()
            self.addCleanup(os.close, ours)
            self.addCleanup(os.close, terminal)
            done = subprocess.run([*command, 'cp1252'], env=env, timeout=120, stdout=terminal)
        self.assertEqual(done.returncode, 0)

    def test_streams_that_the_caller_closed(self):
        script = self.script('print("nobody")', 'exit(emu.call(emu.base + 0x1000))')
        command = [sys.executable, str(LAUNCHER), 'run', str(self.made('b807000000 c3')), str(script)]
        if os.name == 'nt':
            for handle in (0, 0x7FFFFFFC):      # none, and one that isn't of anything
                startup = subprocess.STARTUPINFO(dwFlags=subprocess.STARTF_USESTDHANDLES, hStdInput=0,
                                                 hStdOutput=handle, hStdError=handle)
                self.assertEqual(subprocess.run(command, startupinfo=startup, timeout=120).returncode, 7, hex(handle))
        else:
            done = subprocess.run(['/bin/sh', '-c', 'exec "$@" >&- 2>&-', 'sh', *command], timeout=120)
            self.assertEqual(done.returncode, 7)


class LauncherTest(Case):
    def checkout(self, root, executable=True):
        """A copy of the launcher, and of the executable unless told otherwise."""
        (root / 'bin').mkdir(parents=True)
        shutil.copyfile(LAUNCHER, root / 'bin' / 'pe-emu')
        shutil.copyfile(LAUNCHER.with_name('pe-emu.cmd'), root / 'bin' / 'pe-emu.cmd')
        if executable:
            native = Path(pe.executable())
            (root / 'bin' / 'native' / native.parent.name).mkdir(parents=True)
            shutil.copy(native, root / 'bin' / 'native' / native.parent.name / native.name)
        return root / 'bin' / 'pe-emu'

    def test_missing_executable(self):
        launcher = self.checkout(self.folder() / 'bare', executable=False)
        for args in (('call', 'x', '0'), ('serve', 'x'), ('run', 'x', 'y'), ('--help',)):
            with self.subTest(args=args):
                done = self.tool(*args, launcher=launcher)
                self.assertEqual((done.returncode, done.stdout), (2, ''))
                self.assertIn('build.py', done.stderr)
                self.assertIn('pe-emu', done.stderr)

    def test_an_emulator_that_cannot_start(self):
        launcher = self.checkout(self.folder() / 'broken')
        next((launcher.parent / 'native').glob('*/*')).write_bytes(b'nothing')
        done = self.tool('call', 'x', '0', launcher=launcher)
        self.assertEqual((done.returncode, done.stdout), (1, ''))
        self.assertIn('OSError', done.stderr)

    if os.name == 'nt':         # elsewhere the emulator takes the place of the launcher
        def test_an_emulator_that_crashes(self):
            launcher = self.checkout(self.folder() / 'crash')
            shutil.copy(os.environ['COMSPEC'], next((launcher.parent / 'native').glob('*/*')))
            for number, text in ((-1073741819, '0xc0000005'), (3, '3')):
                done = self.tool('/c', f'exit {number}', launcher=launcher)
                self.assertEqual(done.returncode & 0xFFFFFFFF, number & 0xFFFFFFFF)
                self.assertEqual(done.stderr, f'pe-emu: the emulator itself failed, with exit status {text}\n')
            for number in (0, 1, 2, 141, -1073741510):
                done = self.tool('/c', f'exit {number}', launcher=launcher)
                self.assertEqual((done.returncode & 0xFFFFFFFF, done.stderr), (number & 0xFFFFFFFF, ''))

    def test_paths_with_spaces_and_accents(self):
        root = self.folder() / 'a pasta é' / 'check out ção'
        launcher = self.checkout(root)
        exe = root / 'o programa' / 'fração.exe'
        exe.parent.mkdir()
        exe.write_bytes(build(('b807000000 c3',)))
        script = exe.with_name('média ñ.py')
        script.write_text('print(emu.call(0x401000), Emu(r"%s").call(0x401000), __file__.endswith("média ñ.py"))\n' % exe,
                          encoding='utf-8')
        done = self.tool('run', exe, script, launcher=launcher)
        self.assertEqual((done.returncode, done.stdout, done.stderr), (0, '7 7 True\n', ''))
        done = self.tool('call', exe, '0x401000', launcher=launcher)
        self.assertEqual((done.returncode, done.stdout.split()), (0, ['returned', '0x7']), done.stderr)

    def test_cmd_wrapper(self):
        wrapper = LAUNCHER.with_name('pe-emu.cmd')
        self.assertIn(b'"%wrapper_bin%pe-emu" %*', wrapper.read_bytes())
        if os.name != 'nt':
            return
        self.assertTrue(wrapper.read_bytes().endswith(b'\r\n'))
        root = self.folder() / 'check out ção'
        self.checkout(root)
        exe = root / 'arg dir' / 'with space.exe'
        exe.parent.mkdir()
        exe.write_bytes(build(('b807000000 c3',)))
        wrapper = root / 'bin' / 'pe-emu.cmd'
        env = dict(os.environ, PATH=f'{Path(sys.executable).parent}{os.pathsep}{os.environ["PATH"]}')
        for run in ([str(wrapper), 'call', str(exe), '0x401000'],
                    f'cmd /s /c ""{wrapper}" call "{exe}" 0x401000"'):
            done = subprocess.run(run, capture_output=True, env=env, timeout=120)
            self.assertEqual((done.returncode, done.stdout.split()), (0, [b'returned', b'0x7']), done.stderr)

    def test_through_a_link(self):
        link = self.folder() / 'pe-emu'
        try:
            link.symlink_to(LAUNCHER)
        except OSError as error:
            self.skipTest(f'this system does not allow links, {error}')
        done = self.tool('call', self.made('b807000000 c3'), '0x401000', launcher=link)
        self.assertEqual((done.returncode, done.stdout.split()), (0, ['returned', '0x7']), done.stderr)


if __name__ == '__main__':
    unittest.main()
