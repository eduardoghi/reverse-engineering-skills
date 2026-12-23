"""PE images built in code, and a run of Ghidra's headless analyzer on them.

There is no __init__.py here on purpose, so that the discovery of tests/ doesn't come in. Run these with
python tests/run_ci.py tests/ghidra and GHIDRA_INSTALL_DIR set.
"""
import os
import struct
import subprocess
import tempfile
import unittest
from pathlib import Path

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
SCRIPTS = Path(__file__).resolve().parents[2] / 'ghidra_scripts'
GHIDRA = os.environ.get('GHIDRA_INSTALL_DIR')
needs_ghidra = unittest.skipUnless(GHIDRA, 'GHIDRA_INSTALL_DIR is not set')

TEXT = 0x1000
BASE32, BASE64 = 0x400000, 0x140000000


class Ref:
    """The 32-bit operand that reaches a symbol, absolute on x86 and relative to the next instruction on x64.

    after is the number of immediate bytes that follow the operand in the instruction.
    """

    def __init__(self, name, after=0):
        self.name, self.after = name, after


class Rel:
    """The 32-bit displacement of a call or jump to a symbol."""

    def __init__(self, name):
        self.name = name


class Image:
    """A PE DLL with exported functions, constants in .rdata and variables in .data."""

    def __init__(self, x64=False, base=None, exports=True):
        self.x64, self.exports = x64, exports
        self.base = base if base is not None else BASE64 if x64 else BASE32
        self.functions, self.constants, self.variables, self.imports = [], [], [], []
        self.addresses = {}

    def function(self, name, *code, export=None):
        """code is hexadecimal text, Ref and Rel. export is the exported name, False for none."""
        self.functions.append((name, code, name if export is None else export))

    def constant(self, name, data):
        self.constants.append((name, data))

    def variable(self, name, data):
        self.variables.append((name, data))

    def imported(self, name):
        """A function of ext.dll. __imp_name is the slot that the loader fills with its address."""
        self.imports.append(name)

    def address(self, name):
        return self.addresses[name]

    def hex(self, name):
        """The address as ExportFunctions and AuditTimestep print it."""
        return f'0x{self.addresses[name]:08x}'

    def build(self):
        at = TEXT
        for name, code, _ in self.functions:
            self.addresses[name] = self.base + at
            size = sum(4 if isinstance(part, (Ref, Rel)) else len(bytes.fromhex(part)) for part in code)
            at = (at + size + 0x1F) & ~0xF
        text_size = at - TEXT
        rdata_rva = (at + 0xFFF) & ~0xFFF
        rdata = self._place(self.constants, rdata_rva)
        import_rva = rdata_rva + len(rdata)
        imports = self._imports(import_rva)
        rdata += imports
        exported = sorted((export.encode(), name) for name, _, export in self.functions if export and self.exports)
        directory_rva = rdata_rva + len(rdata)
        directory_size = 40 + 10 * len(exported) + 8 + sum(len(export) + 1 for export, _ in exported)
        data_rva = (directory_rva + directory_size + 0xFFF) & ~0xFFF
        data = self._place(self.variables, data_rva)

        text = bytearray(b'\xcc' * text_size)
        for name, code, _ in self.functions:
            here = self.addresses[name]
            for part in code:
                if isinstance(part, str):
                    raw = bytes.fromhex(part)
                elif isinstance(part, Rel):
                    raw = struct.pack('<i', self.addresses[part.name] - (here + 4))
                elif self.x64:
                    raw = struct.pack('<i', self.addresses[part.name] - (here + 4 + part.after))
                else:
                    raw = struct.pack('<I', self.addresses[part.name])
                offset = here - self.base - TEXT
                text[offset:offset + len(raw)] = raw
                here += len(raw)

        if exported:
            count = len(exported)
            table = directory_rva + 40
            names = table + 10 * count
            strings = b'made.dll\0'
            pointers = []
            for export, _ in exported:
                pointers.append(names + len(strings))
                strings += export + b'\0'
            directory = struct.pack('<IIHHIIIIIII', 0, 0, 0, 0, names, 1, count, count,
                                    table, table + 4 * count, table + 8 * count)
            directory += struct.pack(f'<{count}I', *(self.addresses[name] - self.base for _, name in exported))
            directory += struct.pack(f'<{count}I', *pointers)
            directory += struct.pack(f'<{count}H', *range(count)) + strings
            rdata += directory
        sections = [(b'.text', TEXT, bytes(text), 0x60000020),
                    (b'.rdata', rdata_rva, bytes(rdata) or b'\0', 0x40000040),
                    (b'.data', data_rva, bytes(data) or b'\0', 0xC0000040)]
        directories = [(0, 0)] * 16
        if exported:
            directories[0] = (directory_rva, len(directory))
        if imports:
            directories[1] = (import_rva, 40)
        return self._file(sections, directories)

    def _imports(self, rva):
        """The descriptor of ext.dll, its two tables of one slot per name, and the names."""
        if not self.imports:
            return b''
        word = 8 if self.x64 else 4
        table_size = word * (len(self.imports) + 1)
        lookup, slots = rva + 40, rva + 40 + table_size
        names = slots + table_size
        strings, table = bytearray(), bytearray()
        for i, name in enumerate(self.imports):
            self.addresses[f'__imp_{name}'] = self.base + slots + word * i
            table += (names + len(strings)).to_bytes(word, 'little')
            strings += bytes(2) + name.encode() + b'\0'
            strings += bytes(len(strings) % 2)
        table += bytes(word)
        descriptor = struct.pack('<5I', lookup, 0, 0, names + len(strings), slots) + bytes(20)
        data = descriptor + table + table + strings + b'ext.dll\0'
        return data + bytes(-len(data) % 8)

    def _place(self, symbols, rva):
        data = bytearray()
        for name, value in symbols:
            data += bytes(-len(data) % 8)
            self.addresses[name] = self.base + rva + len(data)
            data += value
        data += bytes(-len(data) % 8)
        return data

    def _file(self, sections, directories):
        def aligned(n, to):
            return (n + to - 1) & ~(to - 1)

        image_size = aligned(sections[-1][1] + len(sections[-1][2]), 0x1000)
        optional = struct.pack('<HBBIIIII', 0x20B if self.x64 else 0x10B, 14, 0, 0, 0, 0, 0, TEXT)
        optional += struct.pack('<Q', self.base) if self.x64 else struct.pack('<II', sections[1][1], self.base)
        optional += struct.pack('<IIHHHHHHIIIIHH', 0x1000, 0x200, 6, 0, 0, 0, 6, 0, 0, image_size, 0x400, 0, 3, 0)
        optional += struct.pack('<QQQQII' if self.x64 else '<IIIIII', 0x100000, 0x1000, 0x100000, 0x1000, 0, 16)
        optional += b''.join(struct.pack('<II', *entry) for entry in directories)
        head = b'MZ'.ljust(0x3C, b'\0') + struct.pack('<I', 0x40) + b'PE\0\0'
        head += struct.pack('<HHIIIHH', 0x8664 if self.x64 else 0x14C, len(sections), 0, 0, 0, len(optional),
                            0x2022 if self.x64 else 0x2102) + optional
        at, body = 0x400, b''
        for name, rva, data, flags in sections:
            raw = data.ljust(aligned(len(data), 0x200), b'\0')
            head += struct.pack('<8sIIIIIIHHI', name, len(data), rva, len(raw), at, 0, 0, 0, 0, flags)
            at, body = at + len(raw), body + raw
        return head.ljust(0x400, b'\0') + body


class Project:
    """A temporary folder with a space in its name, for the program, the Ghidra project and the outputs."""

    def __init__(self):
        self.folder = tempfile.TemporaryDirectory(prefix='ghidra test ')
        self.path = Path(self.folder.name)

    def write(self, name, image):
        program = self.path / name
        program.write_bytes(image.build())
        return program

    def headless(self, program, *options, scripts=()):
        """Import the program, run the scripts and return the log. options are analyzeHeadless arguments, and
        scripts the folders with scripts of a test besides the ones being tested.
        """
        tool = Path(GHIDRA) / 'support' / ('analyzeHeadless.bat' if os.name == 'nt' else 'analyzeHeadless')
        project = self.path / f'project of {program.stem}'
        project.mkdir()
        environment = dict(os.environ)
        environment.setdefault('GHIDRA_HEADLESS_MAXMEM', '1G')
        # The .bat of Windows splits an unquoted list at the semicolons, and the space in the temporary folder
        # makes subprocess quote it
        folders = ';'.join(map(str, (SCRIPTS, *scripts)))
        command = [str(tool), str(project), 'test', '-import', str(program), '-max-cpu', '2',
                   '-scriptPath', folders, *map(str, options)]
        done = subprocess.run(command, capture_output=True, text=True, errors='replace', env=environment,
                              stdin=subprocess.DEVNULL, timeout=600)
        log = done.stdout + done.stderr
        if done.returncode or 'REPORT: Import succeeded' not in log:
            raise AssertionError(f'analyzeHeadless failed with status {done.returncode}\n{log[-4000:]}')
        return log

    def cleanup(self):
        self.folder.cleanup()
