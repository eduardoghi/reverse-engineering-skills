"""Tests of pe-emu over a running process, which the test starts and which loads small DLLs built here.

They need the executable written by `python3 src/pe-emu/build.py`.
"""
import contextlib
import io
import json
import os
import struct
import subprocess
import sys
import unittest

from test_client import BASE64, DATA, TEXT, Case, build, pe

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
PAGE, SIZE = 0x1000, 0x4000
SECOND = BASE64 + 0x10000000
FIVE = 'b805000000 c3'

# Loads the files that it gets, says where everything is and obeys commands until its input closes, so it never outlives
# the test. It only touches its own memory.
HELPER = r'''
import ctypes, json, mmap, os, struct, sys, zlib

PAGE, SIZE = 0x1000, 0x4000
WINDOWS = os.name == 'nt'
if WINDOWS:
    kernel = ctypes.WinDLL('kernel32', use_last_error=True)
    kernel.VirtualAlloc.restype = ctypes.c_size_t
    kernel.VirtualAlloc.argtypes = [ctypes.c_size_t, ctypes.c_size_t, ctypes.c_uint32, ctypes.c_uint32]
    kernel.VirtualProtect.argtypes = [ctypes.c_size_t, ctypes.c_size_t, ctypes.c_uint32, ctypes.c_void_p]
    kernel.VirtualFree.argtypes = [ctypes.c_size_t, ctypes.c_size_t, ctypes.c_uint32]
    NOTHING, DATA, ANY = 1, 4, 0x40

    def protect(at, rights):
        old = ctypes.c_uint32()
        assert kernel.VirtualProtect(at, PAGE, rights, ctypes.byref(old))
        return old.value

    def load(path):
        return ctypes.WinDLL(path)._handle

    def pages():
        return kernel.VirtualAlloc(0, 3 * PAGE, 0x3000, DATA)

    def free(at):
        assert kernel.VirtualFree(at, 0, 0x8000)
else:
    libc = ctypes.CDLL(None, use_errno=True)
    libc.mmap.restype = ctypes.c_size_t
    libc.mmap.argtypes = [ctypes.c_size_t, ctypes.c_size_t, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_long]
    libc.mprotect.argtypes = [ctypes.c_size_t, ctypes.c_size_t, ctypes.c_int]
    libc.munmap.argtypes = [ctypes.c_size_t, ctypes.c_size_t]
    nothing = ctypes.c_ulong(0)
    libc.prctl(0x59616D61, ctypes.c_ulong(-1), nothing, nothing, nothing)   # PR_SET_PTRACER, any process of the user
    NOTHING, DATA, CODE = 0, 3, 5
    ANY, rights_of = 7, {}

    def protect(at, rights):
        assert libc.mprotect(at, PAGE, rights) == 0
        old, rights_of[at] = rights_of.get(at, DATA), rights
        return old

    def map_at(at, size, rights, flags, file=-1):
        got = libc.mmap(at, size, rights, flags, file, 0)
        assert got != ctypes.c_size_t(-1).value and (not at or got == at)
        return got

    def load(path):
        # As Wine does, with the header mapped from the file and the sections in anonymous memory, at the base of the file
        with open(path, 'rb') as file:
            raw = file.read()
            base = struct.unpack_from('<Q', raw, 0x58 + 24)[0]
            map_at(base, SIZE, 0, 0x100022)                 # private, anonymous and only where nothing is
            map_at(base, PAGE, DATA, 0x12, file.fileno())   # private and fixed
        for index, rights in enumerate((CODE, DATA, 1)):
            at = base + PAGE * (index + 1)
            start, size = struct.unpack_from('<II', raw, 0x58 + 0xF0 + 40 * index + 20)[0], PAGE
            size = min(size, struct.unpack_from('<I', raw, 0x58 + 0xF0 + 40 * index + 16)[0])
            map_at(at, PAGE, DATA, 0x32)
            ctypes.memmove(at, raw[start:start + size], size)
            protect(at, rights)
        protect(base, 1)
        return base

    def pages():
        return map_at(0, 3 * PAGE, DATA, 0x22)

    def free(at):
        assert libc.munmap(at, 3 * PAGE) == 0

bases = [load(path) for path in sys.argv[1:]]
own = pages()
ctypes.memset(own, 0x5A, PAGE)
ctypes.memset(own + 2 * PAGE, 0xA5, PAGE)
protect(own + PAGE, NOTHING)
print(json.dumps([os.getpid(), own, *bases]), flush=True)
for line in sys.stdin:
    command, *rest = json.loads(line)
    answer = None
    if command == 'patch':
        at, raw = rest[0], bytes.fromhex(rest[1])
        old = protect(at & -PAGE, ANY)
        ctypes.memmove(at, raw, len(raw))
        protect(at & -PAGE, old)
    elif command == 'free':
        free(own)
    elif command == 'sum':
        answer = zlib.crc32(b''.join(ctypes.string_at(at, size) for at, size in
                                     [*((base, SIZE) for base in bases), (own, PAGE), (own + 2 * PAGE, PAGE)]))
    print(json.dumps(answer), flush=True)
'''


def relative(start, to):
    return struct.pack('<i', to - start - 4)


class Process:
    def __init__(self, test, *paths):
        self.child = subprocess.Popen([PYTHON, '-c', HELPER, *map(str, paths)], stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE, text=True)
        test.addCleanup(self.end)
        self.pid, self.pages, *self.bases = json.loads(self.child.stdout.readline())
        test.assertEqual(self.pid, self.child.pid, 'another program was started between the test and its process')

    def ask(self, *command):
        self.child.stdin.write(json.dumps(command) + '\n')
        self.child.stdin.flush()
        return json.loads(self.child.stdout.readline())

    def patch(self, address, raw):
        self.ask('patch', address, bytes(raw).hex())

    def end(self):
        self.child.kill()
        self.child.wait()
        for pipe in (self.child.stdin, self.child.stdout):
            with contextlib.suppress(OSError):
                pipe.close()


# In a virtual environment on Windows, sys.executable only starts the real one, which would be the process to read
PYTHON = getattr(sys, '_base_executable', None) or sys.executable
NAME = os.path.basename(PYTHON)
DLL = 'b801000000 c3'       # the entry point returns true


class ProcessCase(Case):
    def setUp(self):
        folder = self.folder()
        first, second = folder / 'module.dll', folder / 'overlay.dll'
        self.file = first
        first.write_bytes(build([DLL, '8b05ba0f0000 c3',        # [data]
                                 '488b01 c3',                   # [rcx]
                                 '488911 4889c8 c3',            # [rcx] = rdx
                                 FIVE,
                                 'c3'], x64=True))
        raw = bytearray(build([DLL, 'b82a000000 c3'], x64=True))
        struct.pack_into('<Q', raw, 0x58 + 24, SECOND)
        struct.pack_into('<I', raw, 0x48, 2)                    # another time stamp
        second.write_bytes(raw)
        self.process = Process(self, first, second)
        base, self.overlay = self.process.bases
        self.data = base + DATA
        self.get, self.read, self.write, self.five, self.empty = (base + TEXT + 0x40 * i for i in range(1, 6))

    def open(self, **options):
        emu = pe.Emu(self.file, **dict(dict(pid=self.process.pid, process=NAME), **options))
        self.addCleanup(emu.close)
        return emu


class StateTest(ProcessCase):
    def test_data_of_the_process_with_either_code(self):
        self.process.patch(self.data, b'live')
        self.process.patch(self.five, bytes.fromhex('b809'))
        emu = self.open()
        self.assertEqual((emu.pid, emu.base), (self.process.pid, self.process.bases[0]))
        self.assertEqual(emu.call(self.get), int.from_bytes(b'live', 'little'))
        self.assertEqual(emu.call(self.five), 5)
        emu.write(self.data, 'u32', 77)
        for which, result in (('live', 9), ('file', 5)):
            emu.use_code(which)
            self.assertEqual((emu.call(self.five), emu.call(self.get)), (result, 77))
        self.assertEqual(self.open(code='live').call(self.five), 9)
        with self.assertRaisesRegex(ValueError, 'which is not file or live'):
            emu.use_code('other')

    def test_a_handler_reads_the_memory_of_the_process(self):
        self.process.patch(self.process.pages, b'a text\0')
        emu = self.open()
        found = []
        emu.on(self.empty, lambda emu, args: found.append(args.text(0)))
        emu.call(self.empty, self.process.pages)
        self.assertEqual(found, ['a text'])

        def switch(emu, args):
            emu.use_code('live')
        emu.on(self.empty, switch)
        with self.assertRaisesRegex(ValueError, "can't be switched while a handler is running"):
            emu.call(self.empty)

    def test_a_page_that_arrives_after_a_snapshot(self):
        emu, late = self.open(), self.process.pages + 2 * PAGE
        emu.call(self.write, self.process.pages, 1)
        state = emu.snapshot()
        for _ in range(2):
            emu.call(self.write, late, 2)
            emu.call(self.write, self.process.pages, 3)
            self.assertIn((late, b'\xa5' * 4, b'\2\0\0\0'), emu.changes(state))
            self.assertIn((self.process.pages, b'\1\0\0\0', b'\3\0\0\0'), emu.changes(state))
            emu.restore(state)
            self.assertEqual(emu.changes(state), [])
            self.assertEqual(emu.call(self.read, late), 0xA5A5A5A5A5A5A5A5)
            self.assertEqual(emu.call(self.read, self.process.pages), 1)
        # The same through the restore of calls, which gives each case the state of the snapshot
        cases = [(late, 5), (self.process.pages, 6)]
        self.assertEqual(emu.calls(self.write, cases, restore=state), [late, self.process.pages])
        self.assertEqual(emu.call(self.read, late), 0xA5A5A5A5A5A5A5A5)

    def test_pages_that_disappear(self):
        emu, late = self.open(), self.process.pages + 2 * PAGE
        with self.assertRaisesRegex(pe.Fault, r'read of 8 bytes at .*\n  0x[0-9a-f]+ of process \d+ '
                                              "can't be read, its protection doesn't allow it"):
            emu.call(self.read, self.process.pages + PAGE)
        self.process.ask('free')
        with self.assertRaisesRegex(pe.Fault, "can't be read, there is no memory there"):
            emu.call(self.read, late)
        with self.assertRaisesRegex(ValueError, 'there is no memory there'):
            emu.load(late, 4)

    def test_a_process_that_ends(self):
        emu = self.open()
        emu.call(self.read, self.process.pages)
        self.process.child.kill()
        if os.name == 'nt':
            self.process.child.wait()
        else:       # its number can go to another program after a wait that collects it
            os.waitid(os.P_PID, self.process.pid, os.WEXITED | os.WNOWAIT)
        self.assertEqual(emu.call(self.read, self.process.pages), 0x5A5A5A5A5A5A5A5A)
        self.assertEqual(emu.call(self.five), 5)
        ended = f'process {self.process.pid} has ended'
        with self.assertRaisesRegex(pe.Fault, ended):
            emu.call(self.read, self.overlay)
        for ask in (lambda: emu.use_code('live'), emu.code_changes, lambda: emu.load(self.overlay, 4)):
            with self.assertRaisesRegex(ValueError, ended):
                ask()
        with self.assertRaisesRegex(ValueError, ended):
            self.open()

    def test_the_memory_of_the_process_does_not_change(self):
        before = self.process.ask('sum')
        emu = self.open()
        state = emu.snapshot()
        for place in (self.data, self.process.pages, self.process.pages + 2 * PAGE, self.overlay + DATA):
            emu.call(self.write, place, 0x1122334455667788)
            emu.write(place + 16, 'u32', 1, 2, 3)
        emu.stub(self.five, 1)
        emu.patch(self.overlay + TEXT, b'\xcc' * 16)
        emu.use_code('live')
        emu.code_changes()
        emu.restore(state)
        emu.close()
        self.assertEqual(self.process.ask('sum'), before)


class CodeTest(ProcessCase):
    def setUp(self):
        super().setUp()
        self.answer = self.overlay + TEXT + 0x40
        self.jump = b'\xe9' + relative(self.five + 1, self.answer)

    def test_a_hook_into_another_module(self):
        emu = self.open()
        self.assertEqual(emu.code_changes(), [])
        self.process.patch(self.five, self.jump)
        self.process.patch(self.empty, b'\x90')
        (address, old, new, target), other = emu.code_changes()
        self.assertEqual((address, target), (self.five, 'overlay.dll+0x1040'))
        self.assertEqual(new, self.jump[:len(new)])
        self.assertEqual(old, bytes.fromhex('b805000000')[:len(new)])
        self.assertEqual(other, (self.empty, b'\xc3', b'\x90', None))
        emu.use_code('live')
        self.assertEqual(emu.call(self.five), 42)

        said = io.StringIO()
        with contextlib.redirect_stderr(said):
            self.assertEqual(len(emu.code_changes(limit=1)), 1)
        self.assertEqual(said.getvalue(), 'pe-emu: only the first 1 changes of the code are listed\n')

    def test_the_diff_of_the_command_line(self):
        self.process.patch(self.five, self.jump)
        names = self.folder() / 'names.txt'
        # The addresses of the file, wherever the process has it
        names.write_text(f'{BASE64 + TEXT + 0x100:#x} Update\n', encoding='utf-8')
        code, out = self.run_tool('diff', self.file, '--pid', self.process.pid, '--process', NAME, '--names', names)
        self.assertEqual(code, 0)
        lines = out.splitlines()
        self.assertRegex(lines[0], r'^\d bytes of code differ in 1 function$')
        self.assertEqual(lines[1], f'  {self.five:#x} Update')
        self.assertRegex(lines[2], rf'^    {self.five:#x}  b8[0-9a-f]+ -> e9[0-9a-f]+  to overlay\.dll\+0x1040$')
        self.assertEqual(len(lines), 3)

    def test_a_script_takes_the_process(self):
        self.process.patch(self.five, self.jump)
        script = self.script(f'print(emu.pid, emu.call({self.five}), Emu({str(self.file)!r}).pid)')
        for options, result in (((), 5), (('--code', 'live'), 42)):
            code, out = self.run_tool('run', self.file, '--pid', self.process.pid, '--process', NAME, *options, script)
            self.assertEqual((code, out), (0, f'{self.process.pid} {result} None\n'))
        code, out = self.run_tool('call', self.file, self.five, '--code=live', f'--pid={self.process.pid}',
                                  f'--process={NAME}')
        self.assertEqual((code, out), (0, 'returned 0x2a\n'))


class RefusalTest(ProcessCase):
    def refused(self, message, file=None, **options):
        options = {**dict(pid=self.process.pid, process=NAME), **options}
        with self.assertRaisesRegex(ValueError, message):
            pe.Emu(file or self.file, **options)

    def test_another_program(self):
        self.refused('and not module.dll', process=None)
        self.refused('and not other.exe', process='other.exe')
        self.refused('is empty', process='')

    def test_what_is_not_a_process(self):
        # Past every number that Windows and Linux give to a process, so it opens nobody
        self.refused('there is no process 4294967292', pid=2**32 - 4)
        for option, value, message in (('--pid', '-1', 'too large'), ('--pid', 'abc', 'abc'), ('--pid', 2**32, 'too large'),
                                       ('--code', 'other', 'there is no code called other')):
            with self.subTest(option=option, value=value):
                options = {'--pid': self.process.pid, '--process': NAME, option: value}
                done = self.tool('call', self.file, self.five, *(f'{name}={value}' for name, value in options.items()))
                self.assertEqual((done.returncode, done.stdout), (2, ''))
                self.assertIn(message, done.stderr)

    def test_another_file(self):
        raw = bytearray(self.file.read_bytes())
        struct.pack_into('<I', raw, 0x48, 9)
        other = self.folder() / 'module.dll'
        other.write_bytes(raw)
        self.refused('another build of module.dll loaded, with another time stamp', file=other)
        absent = self.folder() / 'absent.dll'
        absent.write_bytes(raw)
        self.refused("absent.dll isn't loaded in the process", file=absent)
        # A copy is the same build
        copy = self.folder() / 'copy.dll'
        copy.write_bytes(self.file.read_bytes())
        emu = pe.Emu(copy, pid=self.process.pid, process=NAME)
        self.addCleanup(emu.close)
        self.assertEqual(emu.base, self.process.bases[0])

    def test_options_that_do_not_go_together(self):
        self.refused("--base can't be used with --pid", base=0x10000000)
        done = self.tool('call', self.file, self.five, '--process', NAME)
        self.assertEqual((done.returncode, done.stdout), (2, ''))
        self.assertIn('need the number of the process, in --pid', done.stderr)
        emu = pe.Emu(self.file)
        self.addCleanup(emu.close)
        self.assertIsNone(emu.pid)
        for ask in (lambda: emu.use_code('live'), emu.code_changes):
            with self.assertRaisesRegex(ValueError, 'open the file with --pid'):
                ask()


if __name__ == '__main__':
    unittest.main()
