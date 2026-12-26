"""ExportFunctions.java, and the round trip of its list through ApplyNames.java."""
import os
import re
import unittest
from pathlib import Path

from harness import Image, Project, Ref, Rel, needs_ghidra

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py

# x64 drivers and kernels live in the upper half of the address space, past the range of a signed number
HIGH = 0xFFFFF80000400000
# A file where every write fails, as in a full disk. Windows has none
FULL = Path('/dev/full')
UPDATE, TICK = '?Update@Physics@@YAXXZ', '?Tick@Body@Physics@@YAXXZ'


def program(x64, exports=True, huge=False):
    image = Image(x64=x64, base=HIGH if x64 else None, exports=exports)
    image.variable('counter', bytes(8))
    image.function('target', '8b05', Ref('counter'), 'c3')
    image.function('thunk', 'e9', Rel('target'), export=False)
    image.function(UPDATE, 'e8', Rel('thunk'), 'c3')
    image.function(TICK, 'e8', Rel(UPDATE), 'e8', Rel('hidden'), 'c3')
    image.function('hidden', 'ff05', Ref('counter'), 'c3', export=False)
    for i in range(10):
        image.function(f'caller{i}', 'e8', Rel('popular'), 'c3')
    image.function('popular', 'ff05', Ref('counter'), 'c3')
    image.imported('Wait')
    image.function('importThunk', 'ff25', Ref('__imp_Wait'), export=False)
    image.function('waits', 'e8', Rel('importThunk'), 'c3')
    if huge:
        # More instructions than the decompiler takes, so that one function fails on purpose
        image.function('huge', 'ffc0ffc8' * 50500, 'c3', export=False)
    return image


def names(image):
    """What Ghidra calls each function after its analysis."""
    special = {UPDATE: 'Physics::Update', TICK: 'Physics::Body::Tick', 'thunk': 'target',
               'hidden': f'FUN_{image.address("hidden"):08x}', 'importThunk': 'EXT.DLL::Wait'}
    return [(image.address(name), special.get(name, name)) for name, _, _ in image.functions if name != 'huge']


def listing(pairs):
    return [f'0x{address:08x} {name}' for address, name in sorted(pairs)]


class ExportCase:
    def lines(self, name):
        return (self.project.path / name).read_text(encoding='utf-8').splitlines()

    def blocks(self, name):
        """The code file as (comment line, the lines that follow it), one for each function asked for."""
        blocks = []
        for line in self.lines(name):
            if re.match(r'// (0x[0-9a-f]+ |no function holds )', line):
                blocks.append((line, []))
            else:
                blocks[-1][1].append(line)
        return blocks

    def test_no_script_failed(self):
        self.assertNotIn('SCRIPT ERROR', self.log)


class AnalyzedCase(ExportCase):
    x64 = False
    REFUSED = ()

    @classmethod
    def setUpClass(cls):
        cls.project = project = Project()
        cls.addClassCleanup(project.cleanup)
        image = cls.image = program(cls.x64)
        exe = project.write(f'made{64 if cls.x64 else 32}.exe', image)
        functions, code = project.path / 'functions.txt', project.path / 'code of two.c'
        wanted = [
            image.hex(TICK), f'0x{image.address("target") + 6:x}', image.hex('target'), image.hex('counter'),
            f'{image.address("popular"):08x}', f'0X{image.address(UPDATE):X}',
        ]
        options = ['-postScript', 'ExportFunctions.java', functions, code, *wanted]
        for i, arguments in enumerate(cls.REFUSED):
            options += ['-postScript', 'ExportFunctions.java',
                        *(project.path / f'refused{i}.txt' if a == 'OUT' else a for a in arguments)]
        if FULL.exists():
            options += ['-postScript', 'ExportFunctions.java', FULL, project.path / 'kept.c', image.hex('target'),
                        '-postScript', 'ExportFunctions.java', project.path / 'again.txt', FULL, image.hex('target')]
        options += ['-postScript', 'ApplyNames.java', functions,
                    '-postScript', 'ExportFunctions.java', project.path / 'applied.txt']
        cls.log = project.headless(exe, *options)

    def test_every_function_once_in_address_order(self):
        self.assertEqual(self.lines('functions.txt'), listing(names(self.image)))

    def test_lines_are_what_pe_emu_reads(self):
        for line in self.lines('functions.txt'):
            self.assertRegex(line, r'^0x[0-9a-f]{8,16} \S+$')

    def test_code_of_each_function_asked_for_once(self):
        image = self.image
        headers = [header for header, _ in self.blocks('code of two.c')]
        first_callers = ', '.join(f'{image.hex(f"caller{i}")} caller{i}' for i in range(8))
        self.assertEqual(headers, [
            f'// {image.hex(TICK)} Physics::Body::Tick',
            # Asked by an address in the middle and then by its start
            # Physics::Update calls it through a thunk
            f'// {image.hex("target")} target, called by {image.hex(UPDATE)} Physics::Update',
            f'// no function holds {image.hex("counter")}',
            f'// {image.hex("popular")} popular, called by {first_callers} and 2 more',
            f'// {image.hex(UPDATE)} Physics::Update, called by {image.hex(TICK)} Physics::Body::Tick',
        ])
        for header, body in self.blocks('code of two.c'):
            text = '\n'.join(body)
            if header.startswith('// no function'):
                self.assertEqual(text.strip(), '')
            else:
                self.assertIn('return', text, header)

    if FULL.exists():
        def test_a_file_that_was_not_written_whole_is_told(self):
            self.assertEqual(self.log.count('ExportFunctions: /dev/full is incomplete, because writing it failed'), 2)
            # Only the three lists that were written have a count, and the C is there without its list
            self.assertEqual(self.log.count(f'ExportFunctions: {len(self.image.functions)} functions'), 3)
            self.assertEqual(self.blocks('kept.c')[0], self.blocks('code of two.c')[1])

    def test_applying_the_list_to_the_same_program_changes_nothing(self):
        count = len(self.image.functions)
        self.assertIn(f'ApplyNames: renamed 0, created 0, unchanged {count}, failed 0', self.log)
        self.assertEqual(self.lines('applied.txt'), self.lines('functions.txt'))


@needs_ghidra
class ExportX86Test(AnalyzedCase, unittest.TestCase):
    REFUSED = (
        (), ('OUT', 'OUT'), ('OUT', 'OUT', 'zz'), ('OUT', 'OUT', '0x401000', '0x100000000'), ('OUT', 'OUT', '-1'),
    )

    def test_wrong_arguments_write_nothing(self):
        self.assertEqual(self.log.count('ExportFunctions.java> usage: ExportFunctions.java'), 2)
        for address in ('zz', '0x100000000', '-1'):
            self.assertIn(f'{address} is not an address of this program', self.log)
        self.assertEqual(list(self.project.path.glob('refused*')), [])


@needs_ghidra
class ExportX64Test(AnalyzedCase, unittest.TestCase):
    x64 = True


@needs_ghidra
class RoundTripTest(ExportCase, unittest.TestCase):
    """A program without functions gets them from a list, as one analyzed in another project would give."""

    @classmethod
    def setUpClass(cls):
        cls.project = project = Project()
        cls.addClassCleanup(project.cleanup)
        image = cls.image = program(True, exports=False, huge=True)
        exe = project.write('stripped.exe', image)
        cls.want = listing(names(image) + [(image.address('huge'), 'huge')])
        source = project.path / 'names to apply.txt'
        source.write_text(''.join(line + '\n' for line in cls.want), encoding='utf-8')
        # Without its end, as a full disk leaves a list
        cut = project.path / 'cut.txt'
        cut.write_text(f'{cls.want[0]}\n\n' + f'{cls.want[1].split()[0]}\n' * 21, encoding='utf-8')
        cls.log = project.headless(
            exe, '-noanalysis',
            '-postScript', 'ExportFunctions.java', project.path / 'empty.txt',
            '-postScript', 'ApplyNames.java', source,
            '-postScript', 'ExportFunctions.java', project.path / 'functions.txt', project.path / 'code.c',
            image.hex('huge'), image.hex('target'),
            '-postScript', 'ApplyNames.java', project.path / 'functions.txt',
            '-postScript', 'ApplyNames.java', cut)

    def test_program_without_functions(self):
        self.assertEqual(self.lines('empty.txt'), [])
        self.assertIn('ExportFunctions: 0 functions', self.log)

    def test_the_list_comes_back(self):
        self.assertIn(f'ApplyNames: renamed 0, created {len(self.want)}, unchanged 0, failed 0', self.log)
        self.assertEqual(self.lines('functions.txt'), self.want)
        self.assertIn(f'ApplyNames: renamed 0, created 0, unchanged {len(self.want)}, failed 0', self.log)

    def test_a_line_without_a_name_fails(self):
        # The last one is only counted
        self.assertEqual(self.log.count(f'ApplyNames: {self.want[1].split()[0]}: there is no name after the address'), 20)
        self.assertIn('ApplyNames: renamed 0, created 0, unchanged 1, failed 21', self.log)

    def test_a_function_that_does_not_decompile(self):
        (huge, why), (target, code) = self.blocks('code.c')
        self.assertEqual(huge, f'// {self.image.hex("huge")} huge')
        self.assertRegex(why[0], r'^// not decompiled: .*maximum allowable instructions')
        self.assertIn(f'ExportFunctions: could not decompile {self.image.hex("huge")} huge', self.log)
        # The next one is still written
        self.assertIn('target', target)
        self.assertIn('return', '\n'.join(code))


if __name__ == '__main__':
    unittest.main()
