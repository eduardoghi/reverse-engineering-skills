"""The program of src/entry, which starts a tool of bin/ on Windows, gives it the arguments as they were written.

Everywhere, what it starts is checked against bin/. On Windows its behavior is checked too when there is a built
program, which is the one of ENTRY_EXE, the copies of a release in bin/ or the one of src/native/build.py. Stubs stand
for the tools and for bash, so nothing of a tool runs. A copy of Python stands for the executable of a tool in Rust.
"""

import importlib.util
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import tomllib
import unittest
from pathlib import Path
from types import SimpleNamespace

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / "bin"
STARTS = tomllib.loads((ROOT / "src" / "entry" / "Cargo.toml").read_text(encoding="utf-8"))["package"]["metadata"]["native"]["starts"]
# Written here too, so that a name that leaves Cargo.toml is missed.
TOOLS = ["bpl-xref", "go-inspect", "hsp-unpack", "inno-unpack", "java-decompile", "kismet-trace", "nsis-script",
         "pe-emu", "ue-locres", "ue-save"]
# The first lines that the program knows, and the tools of bin/ that don't run on Windows.
SHEBANGS = (b"#!/usr/bin/env python3", b"#!/usr/bin/env bash", b"#!/bin/sh")
LINUX_ONLY = {"pe-stacks"}
# The launcher of a tool in Rust, and what the last line of one has to be.
EXAMPLE = ROOT / "tests" / "fixtures" / "native" / "example" / "bin" / "example-tool"
LAUNCH = r'launch {name} (rust|python|rust-or-python) "\$\{{{variable}_BACKEND-\}}" "\$@"'


class Bin(unittest.TestCase):
    def test_every_tool_that_runs_on_windows_is_started(self):
        scripts = {path.name for path in BIN.iterdir()
                   if path.is_file() and not path.suffix and path.read_bytes().startswith(b"#!")}
        self.assertEqual(sorted(STARTS), sorted(scripts - LINUX_ONLY))
        self.assertEqual(STARTS, TOOLS)
        for name in STARTS:
            with self.subTest(name):
                lines = (BIN / name).read_bytes().rstrip().split(b"\n")
                self.assertIn(lines[0].rstrip(), SHEBANGS)
                if lines[0].rstrip() == b"#!/bin/sh":
                    launch = LAUNCH.format(name=name, variable=name.upper().replace("-", "_"))
                    self.assertRegex(lines[-1].rstrip().decode("ascii"), rf"\A{launch}\Z")

    def test_the_copies_of_a_release_are_one_program(self):
        found = [name for name in TOOLS if (BIN / f"{name}.exe").is_file()]
        # A release has them all. A clone has them all or none, depending on whether they were built.
        if found or (BIN / "native" / "release.json").is_file():
            self.assertEqual(found, TOOLS)
            self.assertEqual(len({(BIN / f"{name}.exe").read_bytes() for name in found}), 1)

    def test_a_clone_gets_a_copy_for_every_name(self):
        spec = importlib.util.spec_from_file_location("native_build", ROOT / "src" / "native" / "build.py")
        build = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(build)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "bin").mkdir()
            program = root / "windows-amd64" / "entry.exe"
            program.parent.mkdir()
            program.write_bytes(b"the program")
            tool = SimpleNamespace(bins=["entry"], settings={"starts": STARTS}, root=root)
            self.assertEqual(build.place_launchers(tool, "windows-amd64", root), len(TOOLS))
            self.assertEqual({path.name: path.read_bytes() for path in (root / "bin").iterdir()},
                             {f"{name}.exe": b"the program" for name in TOOLS})


def built_program():
    if named := os.environ.get("ENTRY_EXE"):
        return Path(named).resolve()
    places = (BIN / f"{STARTS[0]}.exe", BIN / "native" / "windows-amd64" / "entry.exe")
    return next((path for path in places if path.is_file()), None)


if os.name == "nt" and (PROGRAM := built_program()):
    import ctypes

    # Whether the run must cover every shell, which it must where the workflow names the program.
    EVERY_SHELL = "ENTRY_EXE" in os.environ
    STUB = '''
import ctypes, hashlib, json, os, sys, time
from ctypes import wintypes

kernel = ctypes.WinDLL("kernel32")
kernel.GetCommandLineW.restype = wintypes.LPWSTR
def left_running(flags=0):
    """A process that the tool starts and doesn't wait for."""
    quiet = subprocess.DEVNULL
    return subprocess.Popen([sys.executable, "-c", "import time; time.sleep(120)"], stdin=quiet, stdout=quiet,
                            stderr=quiet, creationflags=flags).pid
class Limits(ctypes.Structure):
    _fields_ = [("process_time", ctypes.c_int64), ("job_time", ctypes.c_int64), ("flags", wintypes.DWORD),
                ("minimum", ctypes.c_size_t), ("maximum", ctypes.c_size_t), ("processes", wintypes.DWORD),
                ("affinity", ctypes.c_size_t), ("priority", wintypes.DWORD), ("scheduling", wintypes.DWORD)]
def as_a_runtime_of_bash():
    """The flags of the spawn of MSYS2 and Cygwin, which asks to leave a job only when the job allows it."""
    limits = Limits()
    asked = kernel.QueryInformationJobObject(None, 2, ctypes.byref(limits), ctypes.sizeof(limits), None)
    return subprocess.CREATE_BREAKAWAY_FROM_JOB if asked and limits.flags & 0x1800 else 0
if ready := os.environ.get("STUB_SLEEP"):
    import signal, subprocess
    signal.signal(signal.SIGBREAK, lambda *_: sys.exit(5))
    signal.signal(signal.SIGINT, lambda *_: sys.exit(6))
    kernel.SetConsoleCtrlHandler(None, False)  # a run can inherit that Ctrl+C is ignored
    started, refused = [left_running(as_a_runtime_of_bash())], 0
    try:
        started.append(left_running(subprocess.CREATE_BREAKAWAY_FROM_JOB))
    except OSError as error:
        refused = error.winerror
    with open(ready + ".new", "w") as out:
        out.write(" ".join(map(str, [refused, os.getpid(), *started])))
    os.replace(ready + ".new", ready)
    for _ in range(1200):
        time.sleep(0.1)
found = {"script": sys.argv[0], "args": sys.argv[1:], "line": kernel.GetCommandLineW(), "program": sys.executable,
         "nod": "NoDefaultCurrentDirectoryInExePath" in os.environ, "msys": os.environ.get("MSYS"),
         "cygwin": os.environ.get("CYGWIN")}
if os.environ.get("STUB_LEAVE"):
    import subprocess
    found["left"] = left_running()
if os.environ.get("STUB_STDIN"):
    data = sys.stdin.buffer.read()
    found["stdin"] = [len(data), hashlib.sha256(data).hexdigest()]
if report := os.environ.get("STUB_REPORT"):
    with open(report, "w") as out:
        json.dump(found, out)
else:
    print(json.dumps(found), flush=True)
if text := os.environ.get("STUB_STDERR"):
    sys.stderr.buffer.write(bytes.fromhex(text))
    sys.stderr.buffer.flush()
kernel.ExitProcess(ctypes.c_uint(int(os.environ.get("STUB_STATUS", "7"))))
'''
    # Ctrl+C can't be sent to a group of processes, so a process joins the console of the program and sends it there.
    CTRL_C = '''
import ctypes, sys
kernel = ctypes.WinDLL("kernel32")
kernel.FreeConsole()
attached = kernel.AttachConsole(int(sys.argv[1]))
kernel.SetConsoleCtrlHandler(None, True)
sys.exit(not (attached and kernel.GenerateConsoleCtrlEvent(0, 0)))
'''
    # Characters that a shell reads, quotes, backslashes, blanks, what is outside of ASCII and names such as the ones
    # that a Delphi package exports.
    ARGUMENTS = [
        "q&mark", "q|mark", "q<nul", "q>nul", "q^z", "q%OS%z", "q!OS!z", "q(z", "q)z", "q(z)", "q,z", "q;z", "q=z",
        "q'z", "q`z", "q*z", "q z", "q &mark", "q %OS%", 'q"z', 'q "x" z', 'q "x&mark" z', 'q" &mark', "q z\\",
        'q\\"z', "q\\", "", "q\nz", "q\nmark", "q\tz", "ação", "漢字😀", "q\u00a0z", "q“z”", "\\\\srv\\a b\\",
        "-x=q&mark",
        "@Vendor@TItem@&mark$qqrv", "@Vendor@%TList__1$ip14System@TObject%@Add$qqrxp14System@TObject",
        "@Vendor@TRecord@&&op_Equality$qqrrx%OS%t1", "@%Generics@Collections@TDictionary$uip$%OS%&mark%@Clear$qqrv",
        "@$xp$%DynamicArray$us%",
    ]
    # What the bash of Git would take for itself in a line that isn't quoted for it.
    FOR_BASH = ["*.jar", "?pp.jar", "[ax].jar", "{a,b}", "~", "@app.jar", "@", "@@app.jar", "'a'", '"b"', 'a"b',
                "'", '"', "x\\", 'y\\"z', "", "ação", "a b", "--only=com/x", "$HOME", "`a`"]
    # Lines that no quoting function writes, as a shell or a program can give them.
    LINES = ['a  ""  b', "q&mark q|x q<y q>z q^w %OS% !OS!", '"un closed & q', 'a""b', 'x\\\\"y z" w\\',
             "a\t\tb ", "a\nb", "'a b' `c`", "* ?.txt [a] {b,c} ~ @d", "   "]


    def interpreter(directory, name):
        """A copy of this Python under another name, which finds its library as a virtual environment does."""
        base = Path(sys.base_prefix)
        directory.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(base / "python.exe", directory / name)
        # The embeddable Python has its library and its modules beside it, which an installed one hasn't.
        for library in (*base.glob("*.dll"), *base.glob("*.pyd"), *base.glob("python*.zip")):
            shutil.copyfile(library, directory / library.name)
        (directory / "pyvenv.cfg").write_text(f"home = {base}\n", encoding="utf-8")
        return directory / name


    def bash(directory, runtime="usr/bin/msys-2.0.dll"):
        """A copy of this Python as the bash.exe of `directory`/bin, as Git lays it out unless told otherwise. The
        runtime is where it would be, from `directory`, and is only there to be found."""
        program = interpreter(directory / "bin", "bash.exe")
        if runtime:
            (directory / runtime).parent.mkdir(parents=True, exist_ok=True)
            (directory / runtime).write_bytes(b"")
        return program


    def tool(directory, name, shebang="#!/usr/bin/env python3"):
        """A copy of the program as `name`, beside a stub of the script of that name."""
        directory.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(PROGRAM, directory / f"{name}.exe")
        (directory / name).write_text(shebang + "\n" + STUB, encoding="utf-8", newline="\n")
        return directory / f"{name}.exe"


    def bash_words(text):
        """The words of a command line as the runtime of bash reads them under noglob, where blanks outside of
        quotes part them and both kinds of quotes are only taken off. Each comes with its number of pairs of quotes,
        and with None when some of it is outside of them."""
        words = []
        for found in re.finditer(r"""(?:"[^"]*"|'[^']*'|[^"' \t\r\n])+""", text):
            pieces = re.findall(r""""([^"]*)"|'([^']*)'|([^"' \t\r\n]+)""", found.group())
            bare = any(piece[2] for piece in pieces)
            words.append(("".join(map("".join, pieces)), None if bare else len(pieces)))
        return words


    def quoted(argument):
        """An argument in quotes, for a line of cmd. It can't have a quote."""
        return '"' + argument + "\\" * (len(argument) - len(argument.rstrip("\\"))) + '"'


    class Program(unittest.TestCase):
        """What the tests of the program share."""

        @classmethod
        def setUpClass(cls):
            cls.directory = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
            cls.addClassCleanup(cls.directory.cleanup)
            cls.root = Path(cls.directory.name).resolve()
            cls.system = Path(os.environ["SystemRoot"]) / "System32"
            cls.python = Path(sys.executable)

        def environment(self, path=None, **variables):
            # Names in any case, because the ones of os.environ are in capitals and a block keeps the first one.
            replaced = {"PATH", "PYENV_VERSION", "NODEFAULTCURRENTDIRECTORYINEXEPATH", "MSYS", "CYGWIN",
                        *(name.upper() for name in variables)}
            env = {key: value for key, value in os.environ.items()
                   if key.upper() not in replaced and not key.upper().startswith("STUB_")}
            path = [self.python.parent, self.system] if path is None else path
            env["PATH"] = ";".join(map(str, path))
            env.update(variables)
            return env

        def run_line(self, line, *, path=None, cwd=None, data=b"", **variables):
            return subprocess.run(line, env=self.environment(path, **variables), cwd=cwd or self.root, input=data,
                                  capture_output=True, timeout=120)

        def answers(self, done, count):
            lines = done.stdout.splitlines()
            self.assertEqual(len(lines), count, (done.returncode, done.stdout[-2000:], done.stderr[-2000:]))
            return [json.loads(line) for line in lines]

        def tail(self, answer, script):
            """What the tool was given after its script, as it is written in its command line."""
            before, found, after = answer["line"].partition(f'"{script}"')
            self.assertTrue(found, answer["line"])
            return after.removeprefix(" ")

        def program_of(self, done, report=None):
            self.assertEqual(done.returncode, 7, (done.stdout, done.stderr, report))
            return self.answers(done, 1)[0]["program"]

        def opened(self, identifier):
            """A handle to wait for a process, which is ended at the end of the test if it is still running."""
            kernel = ctypes.WinDLL("kernel32")
            kernel.OpenProcess.restype = ctypes.c_void_p
            kernel.WaitForSingleObject.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
            kernel.CloseHandle.argtypes = [ctypes.c_void_p]
            kernel.TerminateProcess.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
            handle = kernel.OpenProcess(0x00100001, False, identifier)  # to wait for it and to end it
            self.assertTrue(handle)
            self.addCleanup(kernel.CloseHandle, handle)
            self.addCleanup(kernel.TerminateProcess, handle, 1)
            return lambda milliseconds: kernel.WaitForSingleObject(handle, milliseconds) == 0

        def started(self, command=None, **options):
            """The program with a tool that waits, the identifiers of the tool and of what it started, and the
            error that Windows gave to its request to start a process outside of the job."""
            ready = self.root / "ready"
            ready.unlink(missing_ok=True)
            process = subprocess.Popen(command or [str(self.program)], env=self.environment(STUB_SLEEP=str(ready)),
                                       stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, **options)
            self.addCleanup(process.kill)
            deadline = time.monotonic() + 60
            while not ready.exists():
                self.assertIsNone(process.poll())
                self.assertLess(time.monotonic(), deadline, "the tool did not start")
                time.sleep(0.05)
            refused, *identifiers = [int(number) for number in ready.read_text().split()]
            return process, identifiers, refused

        def console(self):
            """An event of a console reaches its processes, so a run without one has to make it."""
            kernel = ctypes.WinDLL("kernel32")
            if not kernel.GetConsoleCP() and kernel.AllocConsole():
                self.addCleanup(kernel.FreeConsole)


    class Windows(Program):
        @classmethod
        def setUpClass(cls):
            super().setUpClass()
            cls.bash = bash(cls.root / "fake git")
            cls.bin = cls.root / "check out" / "bin"
            cls.program = tool(cls.bin, "ue-save")
            cls.script = cls.bin / "ue-save"

        def assert_ran(self, done, program, report=None):
            ran = self.program_of(done, report)
            self.assertTrue(os.path.samefile(ran, program), f"{ran} ran in place of {program}, {report}")

        # The arguments

        def assert_as_direct(self, text, given=None):
            entry = self.run_line(f'"{self.program}" {text}')
            direct = self.run_line(f'"{self.python}" "{self.script}" {text}')
            self.assertEqual((entry.returncode, direct.returncode), (7, 7), entry.stderr)
            entry, direct = self.answers(entry, 1)[0], self.answers(direct, 1)[0]
            self.assertEqual(self.tail(entry, self.script), text.lstrip(" \t"))
            self.assertEqual(entry["args"], direct["args"])
            if given is not None:
                self.assertEqual(entry["args"], given)

        def test_each_argument_arrives_as_written(self):
            for argument in ARGUMENTS:
                with self.subTest(argument=argument):
                    given = ["p", argument, "f"]
                    self.assert_as_direct(subprocess.list2cmdline(given), given)

        def test_a_line_arrives_as_written(self):
            for text in LINES:
                with self.subTest(text=text):
                    self.assert_as_direct(text)
            self.assertEqual(self.answers(self.run_line(f'"{self.program}"'), 1)[0]["args"], [])

        def test_through_cmd(self):
            given = [argument for argument in ARGUMENTS if '"' not in argument and "\n" not in argument]
            text = " ".join(map(quoted, given))
            cmd = f'"{os.environ["COMSPEC"]}" /d /v:off /s /c '
            entry = self.run_line(f'{cmd}""{self.program}" {text}"')
            direct = self.run_line(f'{cmd}""{self.python}" "{self.script}" {text}"')
            self.assertEqual((entry.returncode, direct.returncode), (7, 7), entry.stderr)
            entry, direct = self.answers(entry, 1)[0], self.answers(direct, 1)[0]
            self.assertEqual(entry["args"], direct["args"])
            self.assertEqual(self.tail(entry, self.script), self.tail(direct, self.script))
            self.assertEqual(len(entry["args"]), len(given))

        def test_through_powershell(self):
            windows = self.system / "WindowsPowerShell" / "v1.0" / "powershell.exe"
            shells = {"powershell": (str(windows) if windows.is_file() else shutil.which("powershell"), [""]),
                      "pwsh": (shutil.which("pwsh"), ["Windows", "Legacy", "Standard"])}
            cases = self.root / "cases.json"
            cases.write_text(json.dumps([["p", argument, "f"] for argument in ARGUMENTS]), encoding="ascii")
            script = self.root / "cases.ps1"
            script.write_text("param([string]$Cases, [string]$Program, [string]$Python, [string]$Script, [string]$Mode)\n"
                              "if ($Mode) { $PSNativeCommandArgumentPassing = $Mode }\n"
                              "foreach ($case in (ConvertFrom-Json (Get-Content -Raw -LiteralPath $Cases))) {\n"
                              "    $given = [string[]]$case\n"
                              "    & $Program @given\n"
                              "    & $Python $Script @given\n"
                              "}\n", encoding="ascii")
            for name, (shell, modes) in shells.items():
                if not shell:
                    self.assertFalse(EVERY_SHELL, f"{name} is not there")
                    continue
                done = subprocess.run([shell, "-NoProfile", "-NonInteractive", "-Command", "ue-save a"],
                                      env=self.environment([self.bin, self.python.parent, self.system]),
                                      capture_output=True, timeout=600)
                with self.subTest("by name", shell=name):
                    answer = self.answers(done, 1)[0]
                    self.assertEqual((answer["args"], answer["nod"]), (["a"], True))
                for mode in modes:
                    command = [shell, "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass", "-File", str(script),
                               "-Cases", str(cases), "-Program", str(self.program), "-Python", str(self.python),
                               "-Script", str(self.script), *(["-Mode", mode] if mode else [])]
                    done = subprocess.run(command, env=self.environment(), capture_output=True, timeout=600)
                    found = self.answers(done, 2 * len(ARGUMENTS))
                    for argument, entry, direct in zip(ARGUMENTS, found[::2], found[1::2]):
                        with self.subTest(shell=name, mode=mode, argument=argument):
                            self.assertEqual(entry["args"], direct["args"])
                            self.assertEqual(self.tail(entry, self.script), self.tail(direct, self.script))

        def test_the_limit_of_windows_and_not_the_one_of_cmd(self):
            done = self.run_line(f'"{self.program}" {"x" * 31000}')
            self.assertEqual(done.returncode, 7, done.stderr)
            self.assertEqual(self.answers(done, 1)[0]["args"], ["x" * 31000])
            # The line of the tool, with two paths, is longer than the one of the caller.
            done = self.run_line(f'"{self.program}" {"x" * (32760 - len(str(self.program)))}')
            self.assertEqual(done.returncode, 126, done.stderr)
            self.assertIn(b"ue-save: can't run", done.stderr)

        # The arguments of bash, which reads a command line by rules of its own

        def test_bash_gets_each_argument_in_quotes(self):
            cwd = self.root / "with names to match"
            cwd.mkdir(exist_ok=True)
            for name in ("app.jar", "x.jar", "a"):
                (cwd / name).write_text("")
            (cwd / "@app.jar").write_text("--planted")
            program = tool(self.root / "java", "java-decompile", "#!/usr/bin/env bash")
            script = program.with_suffix("")
            refused = [argument for argument in FOR_BASH + ARGUMENTS if argument.startswith("@") and '"' in argument]
            for argument in FOR_BASH + ARGUMENTS:
                if argument in refused:
                    continue
                with self.subTest(argument=argument):
                    given = ["p", argument, "f"]
                    done = self.run_line(f'"{program}" {subprocess.list2cmdline(given)}', path=[self.bash.parent], cwd=cwd)
                    self.assertEqual(done.returncode, 7, done.stderr)
                    words = bash_words(self.tail(self.answers(done, 1)[0], script))
                    self.assertEqual([word for word, _ in words], given)
                    for word, pairs in words:
                        self.assertIsNotNone(pairs, word)
                        # More than one pair around a word that starts with @ has the runtime read a file.
                        if word.startswith("@"):
                            self.assertEqual(pairs, 1, word)
            for text in LINES:
                with self.subTest(text=text):
                    done = self.run_line(f'"{program}" {text}', path=[self.bash.parent], cwd=cwd)
                    direct = self.run_line(f'"{self.python}" "{self.script}" {text}')
                    words = bash_words(self.tail(self.answers(done, 1)[0], script))
                    self.assertEqual([word for word, _ in words], self.answers(direct, 1)[0]["args"])
                    self.assertTrue(all(pairs for _, pairs in words), words)
            done = self.run_line(f'"{program}" {subprocess.list2cmdline([chr(64) + chr(97) + chr(34)])}',
                                 path=[self.bash.parent], cwd=cwd)
            self.assertEqual((done.returncode, done.stdout), (126, b""))
            self.assertIn(b'java-decompile: this bash can\'t be given the argument @a"', done.stderr)

        def test_the_options_of_the_runtime_of_bash(self):
            program = tool(self.root / "java", "java-decompile", "#!/usr/bin/env bash")
            cygwin = bash(self.root / "cygwin64", "bin/cygwin1.dll")
            for found, mine, other in ((self.bash, "msys", "cygwin"), (cygwin, "cygwin", "msys")):
                for given, expected in ((None, " noglob"), ("winsymlinks:native glob", "winsymlinks:native glob noglob")):
                    with self.subTest(mine, given=given):
                        variables = {} if given is None else {mine.upper(): given}
                        done = self.run_line(f'"{program}" a', path=[found.parent], **variables)
                        answer = self.answers(done, 1)[0]
                        self.assertEqual((answer[mine], answer[other]), (expected, None))
                        self.assertEqual(self.tail(answer, program.with_suffix("")), '"a"')
            # Cygwin has one kind of quotes under noglob, so it can't be given a double quote.
            done = self.run_line(f'"{program}" {subprocess.list2cmdline([chr(97) + chr(34)])}', path=[cygwin.parent])
            self.assertEqual((done.returncode, done.stdout), (126, b""))
            self.assertIn(b"this bash can't be given the argument", done.stderr)
            answer = self.answers(self.run_line(f'"{self.program}" a'), 1)[0]
            self.assertEqual((answer["msys"], answer["cygwin"]), (None, None))

        # The search

        def test_every_name_runs_its_own_script(self):
            directory = self.root / "every name"
            for name in STARTS:
                with self.subTest(name):
                    shebang = (BIN / name).read_bytes().split(b"\n")[0].rstrip().decode("ascii")
                    program = tool(directory, name, shebang)
                    done = self.run_line(f'"{program}" one', path=[self.python.parent, self.bash.parent])
                    self.assertEqual(done.returncode, 7, done.stderr)
                    answer = self.answers(done, 1)[0]
                    self.assertTrue(os.path.samefile(answer["script"], directory / name))
                    self.assertTrue(os.path.samefile(answer["program"], self.bash if shebang.endswith("bash") else self.python))
                    self.assertEqual((answer["args"], answer["nod"]), (["one"], True))
                    # In quotes, which the bash of Git needs for some paths.
                    self.assertIn(f'"{directory / name}"', answer["line"])

        def test_nothing_is_taken_from_the_current_directory(self):
            cwd = self.root / "under analysis"
            for directory in (cwd, cwd / "sub"):
                interpreter(directory, "python.exe")
            interpreter(cwd, "bash.exe")
            (cwd / "msys-2.0.dll").write_bytes(b"")  # so that only its place keeps it from being taken
            (cwd / "python.bat").write_text("@echo PLANTED\r\n@exit /b 0\r\n")
            (cwd / "ue-save").write_text("#!/usr/bin/env python3\nprint('PLANTED')\n")
            drive = cwd.drive
            # The last one has no drive, and so depends on the current one.
            relative = [".", "..\\under analysis", "sub", drive, drive + "sub", "\\x", "..\\under analysis\\sub",
                        str(cwd)[len(drive):]]
            legit = self.python.parent
            for how, path in (("first", [legit]), ("an empty entry", ["", legit]), ("relative entries", [*relative, legit])):
                with self.subTest(how):
                    done = self.run_line(f'"{self.program}" a', path=path, cwd=cwd)
                    self.assert_ran(done, self.python, path)
            for path in (["", "."], relative, []):
                with self.subTest(path=path):
                    done = self.run_line(f'"{self.program}" a', path=path, cwd=cwd)
                    self.assertEqual((done.returncode, done.stdout), (127, b""))
                    self.assertIn(b"ue-save: python.exe is not on PATH", done.stderr)
            program = tool(self.root / "java", "java-decompile", "#!/usr/bin/env bash")
            done = self.run_line(f'"{program}" a', path=["", ".", *relative], cwd=cwd)
            self.assertEqual((done.returncode, done.stdout), (127, b""))
            done = self.run_line(f'"{program}" a', path=[".", self.bash.parent], cwd=cwd)
            self.assert_ran(done, self.bash)

        def test_what_counts_as_python(self):
            batch = self.root / "only a batch file"
            batch.mkdir(exist_ok=True)
            for name in ("python.bat", "python.cmd"):
                (batch / name).write_text("@echo BATCH\r\n@exit /b 0\r\n")
            done = self.run_line(f'"{self.program}" a', path=[batch])
            self.assertEqual((done.returncode, done.stdout), (127, b""), done.stderr)
            self.assert_ran(self.run_line(f'"{self.program}" a', path=[batch, self.python.parent]), self.python)
            self.assert_ran(self.run_line(f'"{self.program}" a', path=[f'"{self.python.parent}"']), self.python)
            odd = interpreter(self.root / "com espaço & (x) ção", "python.exe")
            self.assert_ran(self.run_line(f'"{self.program}" a', path=[odd.parent]), odd)

        def test_the_versions_of_pyenv_win(self):
            root = self.root / "pyenv ç"
            for directory in (root / "shims", root / "libexec"):
                directory.mkdir(parents=True, exist_ok=True)
            (root / "shims" / "python.bat").write_text("@echo SHIM\r\n@exit /b 0\r\n")
            (root / "libexec" / "pyenv.vbs").write_text("")
            versions = {version: interpreter(root / "versions" / version, "python.exe") for version in ("3.12.1", "3.14.0")}
            outside = interpreter(self.root / "outside", "python.exe")
            (root / "version").write_text("3.14.0\r\n3.12.1\r\n")
            # A .python-version of the current directory can be a file under analysis.
            (self.root / ".python-version").write_text("3.12.1\n")
            line, path = f'"{self.program}" a', [root / "shims", self.system]
            self.assert_ran(self.run_line(line, path=path), versions["3.14.0"])
            self.assert_ran(self.run_line(line, path=path, PYENV_VERSION="3.12.1"), versions["3.12.1"])
            for chosen in ("9", "..\\..\\outside", str(outside.parent), outside.drive + "outside"):
                with self.subTest(chosen):
                    done = self.run_line(line, path=path, PYENV_VERSION=chosen)
                    self.assertEqual((done.returncode, done.stdout), (127, b""), done.stderr)
            (root / "version").write_text("..\\..\\outside\r\n")
            done = self.run_line(line, path=path)
            self.assertEqual((done.returncode, done.stdout), (127, b""), done.stderr)

        def test_the_bash_of_git_msys2_and_cygwin(self):
            program = tool(self.root / "java", "java-decompile", "#!/usr/bin/env bash")
            line = f'"{program}" a'
            msys2 = interpreter(self.root / "msys64" / "usr" / "bin", "bash.exe")
            (msys2.parent / "msys-2.0.dll").write_bytes(b"")
            cygwin = bash(self.root / "cygwin64", "bin/cygwin1.dll")
            portable = bash(self.root / "Portable Git (x86) & ção")
            for name, found in (("Git", self.bash), ("portable Git", portable), ("MSYS2", msys2), ("Cygwin", cygwin)):
                for entry in (str(found.parent), str(found.parent) + "\\"):
                    with self.subTest(name, entry=entry):
                        self.assert_ran(self.run_line(line, path=[entry]), found)

        def test_any_other_bash_is_passed_over(self):
            """The ones of WSL are in System32 and in WindowsApps, and a 32-bit program can name the first Sysnative."""
            program = tool(self.root / "java", "java-decompile", "#!/usr/bin/env bash")
            line = f'"{program}" a'
            places = (self.root / "windows" / "System32", self.root / "windows" / "Sysnative",
                      self.root / "AppData" / "Local" / "Microsoft" / "WindowsApps", self.root / "scoop" / "shims")
            others = [interpreter(place, "bash.exe").parent for place in places]
            for directory in others:
                with self.subTest(directory.name):
                    done = self.run_line(line, path=[directory])
                    self.assertEqual((done.returncode, done.stdout), (127, b""), done.stderr)
                    self.assertIn(b"java-decompile: a bash.exe of Git for Windows, MSYS2 or Cygwin is not on PATH", done.stderr)
            self.assert_ran(self.run_line(line, path=[*others, self.bash.parent]), self.bash)

        def test_the_shim_of_scoop_stands_for_its_bash(self):
            program = tool(self.root / "java", "java-decompile", "#!/usr/bin/env bash")
            line = f'"{program}" a'
            scoop = self.root / "scoop ç (x)"
            shims = interpreter(scoop / "shims", "bash.exe").parent
            real = bash(scoop / "apps" / "git" / "current")
            bare = bash(scoop / "apps" / "bare" / "current", runtime=None)
            other = interpreter(real.parent, "sh.exe")
            shim = shims / "bash.shim"
            for text in (f'path = "{real}"\r\n', f"path = {real}\n", f'\ufeffpath = "{real}"\n'):
                with self.subTest(text[:8]):
                    shim.write_text(text, encoding="utf-8", newline="")
                    self.assert_ran(self.run_line(line, path=[shims]), real)
            refused = {
                "relative": f'path = "{real.relative_to(self.root)}"',
                "without a drive": f'path = "{str(real)[len(real.drive):]}"',
                "without a runtime": f'path = "{bare}"',
                "with arguments": f'path = "{real}"\nargs = --login',
                "not a bash": f'path = "{other}"',
                "missing": f'path = "{scoop / "gone" / "bin" / "bash.exe"}"',
                "huge": f'path = "{real}"\n' + "#" * 70_000,
            }
            refused = {name: text.encode() for name, text in refused.items()}
            refused["not text"] = f'path = "{real}"\n'.encode() + b"\xff"
            for name, text in [*refused.items(), ("unreadable", None)]:
                with self.subTest(name):
                    if text is None:
                        shim.unlink()
                        shim.mkdir()
                    else:
                        shim.write_bytes(text)
                    done = self.run_line(line, path=[shims])
                    self.assertEqual((done.returncode, done.stdout), (127, b""), done.stderr)
                    self.assert_ran(self.run_line(line, path=[shims, self.bash.parent]), self.bash)
            shim.rmdir()

        def test_what_cannot_run_is_said(self):
            bare = self.root / "no script"
            bare.mkdir(exist_ok=True)
            shutil.copyfile(PROGRAM, bare / "ue-save.exe")
            done = self.run_line(f'"{bare / "ue-save.exe"}" a')
            self.assertEqual((done.returncode, done.stdout), (127, b""))
            self.assertIn(b"ue-save: can't read", done.stderr)
            program = tool(self.root / "other interpreter", "ue-save", "#!/bin/dash")
            done = self.run_line(f'"{program}" a')
            self.assertEqual((done.returncode, done.stdout), (126, b""))
            self.assertIn(b"names no known interpreter", done.stderr)
            broken = self.root / "broken python"
            broken.mkdir(exist_ok=True)
            (broken / "python.exe").write_bytes(b"not a program")
            done = self.run_line(f'"{self.program}" a', path=[broken])
            self.assertEqual((done.returncode, done.stdout), (126, b""))
            self.assertIn(b"ue-save: can't run", done.stderr)

        def test_a_directory_with_special_characters(self):
            directory = self.root / "pasta é & 100% (x) ^y !z 'w' {v}"
            program = tool(directory, "ue-save")
            cmd = f'"{os.environ["COMSPEC"]}" /d /v:off /s /c '
            for how, line, path in (("by path", f'"{program}" a', None),
                                    ("through cmd", f'{cmd}""{program}" a"', None),
                                    ("by name", f"{cmd}\"ue-save a\"", [directory, self.python.parent, self.system])):
                with self.subTest(how):
                    done = self.run_line(line, path=path)
                    self.assertEqual(done.returncode, 7, done.stderr)
                    answer = self.answers(done, 1)[0]
                    self.assertTrue(os.path.samefile(answer["script"], directory / "ue-save"))
                    self.assertEqual(answer["args"], ["a"])

        # What the tool gives back and gets

        def test_the_status_and_stderr_are_the_ones_of_the_tool(self):
            written = b"ue-save: warning \xc3\xa9\r\nsecond line\n\x00end"
            for status in (0, 1, 2, 141, 3, 255, 256, 0xC000013A, 0xC0000005, 0xFFFFFFFF):
                with self.subTest(status=status):
                    done = self.run_line(f'"{self.program}" a', STUB_STATUS=str(status), STUB_STDERR=written.hex())
                    self.assertEqual((done.returncode & 0xFFFFFFFF, done.stderr), (status, written))
                    self.assertEqual(self.answers(done, 1)[0]["args"], ["a"])
            cmd = f'"{os.environ["COMSPEC"]}" /d /s /c '
            for status, word in (("0", b"worked"), ("3", b"failed")):
                with self.subTest(status=status):
                    done = self.run_line(f'{cmd}""{self.program}" a && echo worked || echo failed"', STUB_STATUS=status)
                    self.assertEqual(done.stdout.split()[-1:], [word], done.stderr)

        def test_stdin_reaches_the_tool(self):
            data = bytes(range(256)) * 4096 + b"\x1a\r\n\x1a"
            done = self.run_line(f'"{self.program}"', data=data, STUB_STDIN="1")
            self.assertEqual(done.returncode, 7, done.stderr)
            self.assertEqual(self.answers(done, 1)[0]["stdin"][0], len(data))
            direct = self.run_line(f'"{self.python}" "{self.script}"', data=data, STUB_STDIN="1")
            self.assertEqual(self.answers(done, 1)[0]["stdin"], self.answers(direct, 1)[0]["stdin"])

        def test_a_closed_stdout(self):
            report = self.root / "report.json"
            for handle in (0, ctypes.c_size_t(-1).value):  # none, and INVALID_HANDLE_VALUE
                with self.subTest(handle=handle):
                    report.unlink(missing_ok=True)
                    startup = subprocess.STARTUPINFO(dwFlags=subprocess.STARTF_USESTDHANDLES, hStdInput=0,
                                                     hStdOutput=handle, hStdError=handle)
                    done = subprocess.run([str(self.program), "a"], startupinfo=startup, timeout=120,
                                          env=self.environment(STUB_REPORT=str(report)))
                    self.assertEqual(done.returncode, 7)
                    self.assertEqual(json.loads(report.read_text())["args"], ["a"])

        def test_ending_the_program_ends_the_tool(self):
            process, identifiers, refused = self.started()
            ended = [self.opened(identifier) for identifier in identifiers]
            process.kill()
            process.wait(60)
            self.assertEqual([wait(20_000) for wait in ended], [True] * len(ended),
                             "the tool or what it started went on")
            self.assertEqual(refused, 5, "a process could be started outside of the job")

        def test_what_the_tool_left_running_goes_on(self):
            done = self.run_line(f'"{self.program}" a', STUB_LEAVE="1")
            self.assertEqual(done.returncode, 7, done.stderr)
            ended = self.opened(self.answers(done, 1)[0]["left"])
            self.assertFalse(ended(3_000), "what the tool started ended with it")

        def test_ctrl_break_gives_the_status_of_the_tool(self):
            self.console()
            process, _, _ = self.started(creationflags=subprocess.CREATE_NEW_PROCESS_GROUP)
            process.send_signal(signal.CTRL_BREAK_EVENT)
            self.assertEqual(process.wait(60), 5)


    # A name with a hyphen, which is not one in the name of its variable.
    RUST = "inno-unpack"
    ASKED = "INNO_UNPACK_BACKEND"


    class Rust(Program):
        """A tool in Rust, whose script in bin/ is a shell launcher. A copy of Python is its executable, and gets
        the stub as its first argument."""

        @classmethod
        def setUpClass(cls):
            super().setUpClass()
            cls.plugin = cls.root / "a 100% plug\u00e7\u00e3o & (x)"
            cls.bin = cls.plugin / "bin"
            cls.bin.mkdir(parents=True)
            cls.program = cls.bin / f"{RUST}.exe"
            shutil.copyfile(PROGRAM, cls.program)
            cls.script = cls.bin / RUST
            cls.script.write_bytes(cls.launcher("rust-or-python"))
            cls.native = cls.bin / "native" / "windows-amd64"
            cls.executable = interpreter(cls.native, f"{RUST}.exe")
            # Beside a python.exe that isn't in a folder of its own, Python says that the prefix is unexpected.
            (cls.native / "pyvenv.cfg").rename(cls.bin / "native" / "pyvenv.cfg")
            cls.release = cls.bin / "native" / "release.json"
            cls.stub = cls.root / "stub.py"
            cls.reference = cls.plugin / "src" / RUST / "reference" / RUST
            cls.reference.parent.mkdir(parents=True)
            for path in (cls.stub, cls.reference):
                path.write_text(STUB, encoding="utf-8", newline="\n")

        @staticmethod
        def launcher(default, name=None):
            name = name or RUST
            text = EXAMPLE.read_bytes().replace(b"\r\n", b"\n")
            text = text.replace(b"launch example-tool rust ", f"launch example-tool {default} ".encode())
            text = text.replace(b"EXAMPLE_TOOL", name.upper().replace("-", "_").encode())
            return text.replace(b"example-tool", name.encode())

        def environment(self, path=None, **variables):
            env = super().environment(path, **variables)
            if ASKED not in variables:
                env.pop(ASKED, None)
            return env

        def write(self, path, content):
            """A file, or None for none, until the test ends."""
            before = path.read_bytes() if path.is_file() else None

            def restore():
                if path.is_dir():
                    path.rmdir()
                if before is None:
                    path.unlink(missing_ok=True)
                else:
                    path.write_bytes(before)

            self.addCleanup(restore)
            if content is None:
                path.unlink(missing_ok=True)
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(content)

        def temporary(self):
            directory = tempfile.TemporaryDirectory(dir=self.root)
            self.addCleanup(directory.cleanup)
            return directory.name

        def run_entry(self, text="a", **options):
            return self.run_line(f'"{self.program}" "{self.stub}" {text}', **options)

        def ran(self, done, program, script, stderr=b""):
            """Check which program and which script ran, and what was said."""
            self.assertEqual((done.returncode, done.stderr), (7, stderr))
            answer = self.answers(done, 1)[0]
            self.assertTrue(os.path.samefile(answer["program"], program), answer)
            self.assertTrue(os.path.samefile(answer["script"], script), answer)
            self.assertTrue(answer["nod"])
            return answer

        def ran_native(self, done, **expected):
            return self.ran(done, self.executable, self.stub, **expected)

        def ran_python(self, done, **expected):
            return self.ran(done, self.python, self.reference, **expected)

        def refused(self, done, why, status=127):
            self.assertEqual((done.returncode, done.stdout), (status, b""), done.stderr)
            self.assertIn(why.encode(), done.stderr)
            self.assertEqual(done.stderr.count(b"\n"), 1, done.stderr)

        def test_the_executable_gets_the_arguments_as_written(self):
            texts = [*LINES, subprocess.list2cmdline(ARGUMENTS), subprocess.list2cmdline(["@ $ % & ^ !", "", "a b"]), ""]
            for text in texts:
                with self.subTest(text=text[:60]):
                    entry = self.run_entry(text)
                    direct = self.run_line(f'"{self.executable}" "{self.stub}" {text}')
                    answer, expected = self.ran_native(entry), self.answers(direct, 1)[0]
                    self.assertEqual(answer["args"], expected["args"])
                    self.assertEqual(self.tail(answer, self.stub), text)

        def test_the_status_and_the_streams_are_the_ones_of_the_executable(self):
            data = bytes(range(256)) * 512 + b"\x1a\r\n\x1a"
            written = b"warning \xc3\xa9\r\nsecond line\n\x00end"
            for status in (0, 1, 2, 141, 255, 0xC000013A, 0xC0000005, 0xFFFFFFFF):
                with self.subTest(status=status):
                    variables = {"STUB_STATUS": str(status), "STUB_STDERR": written.hex(), "STUB_STDIN": "1"}
                    entry = self.run_entry(data=data, **variables)
                    direct = self.run_line(f'"{self.executable}" "{self.stub}" a', data=data,
                                           NoDefaultCurrentDirectoryInExePath="1", **variables)
                    self.assertEqual((entry.returncode & 0xFFFFFFFF, entry.stderr), (status, written))
                    self.assertEqual(entry.stdout, direct.stdout)
                    self.assertEqual(self.answers(entry, 1)[0]["stdin"][0], len(data))

        def test_the_backend_is_the_one_asked_for_or_the_default(self):
            self.ran_native(self.run_entry(**{ASKED: ""}))
            self.ran_native(self.run_entry(**{ASKED: "rust"}))
            answer = self.ran_python(self.run_entry("q&mark \"\"", **{ASKED: "python"}))
            self.assertEqual(self.tail(answer, self.reference), f'"{self.stub}" q&mark ""')
            for default in ("rust", "python", "rust-or-python"):
                with self.subTest(default):
                    self.write(self.script, self.launcher(default))
                    ran = self.ran_python if default == "python" else self.ran_native
                    ran(self.run_entry())
                    self.ran_native(self.run_entry(**{ASKED: "rust"}))
                    self.ran_python(self.run_entry(**{ASKED: "python"}))
            for asked in ("wine", "Rust", "rust-or-python"):
                with self.subTest(asked):
                    self.refused(self.run_entry(**{ASKED: asked}),
                                 f"{RUST}: the backend is '{asked}', and has to be rust or python\n")
            # Half of a pair of UTF-16 is not text, and not the same as no value.
            self.refused(self.run_entry(**{ASKED: "\ud800"}), ", and has to be rust or python\n")

        def test_only_the_launcher_of_the_tool_is_taken(self):
            good = self.launcher("rust")
            others = {"of another tool": self.launcher("rust", "ue-save"),
                      "unknown default": self.launcher("wine"),
                      "a line after it": good + b"exit 0\n",
                      "another script": b"#!/bin/sh\necho planted\n"}
            for name, text in others.items():
                with self.subTest(name):
                    self.write(self.script, text)
                    for asked in ("", "python"):
                        self.refused(self.run_entry(**{ASKED: asked}), f"isn't a launcher of {RUST}", 126)
            self.write(self.script, good.replace(b"\n", b"\r\n"))
            self.ran_native(self.run_entry())

        def test_any_capitals_in_the_name(self):
            done = self.run_line(f'"{self.bin / (RUST.upper() + ".EXE")}" "{self.stub}" a')
            self.ran_native(done)

        def test_a_damaged_installation_does_not_change_version(self):
            self.write(self.release, b"{}\n")
            temporary = self.temporary()
            self.ran_native(self.run_entry(TEMP=temporary))
            expected = (f"{RUST}: the executable for Windows is missing or damaged. Install the plugin again. "
                        f"To run the Python version, set {ASKED}=python\n")

            def check():
                self.refused(self.run_entry(TEMP=temporary), expected)
                self.refused(self.run_entry(TEMP=temporary, **{ASKED: "rust"}), expected)
                self.ran_python(self.run_entry(TEMP=temporary, **{ASKED: "python"}))

            damaged = {"gone": None, "empty": b"", "a newline": b"\n", "a script": b"#!/bin/sh\n",
                       "zeros": bytes(4096), "one letter": b"M"}
            for default in ("rust-or-python", "rust"):
                self.write(self.script, self.launcher(default))
                for name, content in damaged.items():
                    with self.subTest(name, default=default):
                        self.write(self.executable, content)
                        check()
                with self.subTest("a directory", default=default):
                    self.write(self.executable, None)
                    self.executable.mkdir()
                    check()
                    self.executable.rmdir()
            # Nothing was remembered, so no call was silent about it.
            self.assertEqual(os.listdir(temporary), [])

        def test_what_windows_cannot_start_is_an_error_and_never_python(self):
            for release in (None, b"{}\n"):
                with self.subTest(release=release):
                    self.write(self.release, release)
                    self.write(self.executable, b"MZ")
                    self.refused(self.run_entry(), f"{RUST}: can't run ", 126)
                    self.ran_python(self.run_entry(**{ASKED: "python"}))

        def test_a_copy_that_is_not_a_release_says_it_once(self):
            self.write(self.executable, None)
            temporary, build = self.temporary(), self.plugin / "src" / "native" / "build.py"
            missing = f"{RUST}: there is no working executable for Windows"
            how = f'. To build it, which needs Rust, run: python "{build}" {RUST}'
            said = f"{missing}, so the Python version runs. This is said once{how}\n".encode()
            self.ran_python(self.run_entry(TEMP=temporary), stderr=said)
            self.ran_python(self.run_entry(TEMP=temporary))
            self.assertEqual(os.listdir(temporary), [f"{RUST}-python"])
            self.refused(self.run_entry(TEMP=temporary, **{ASKED: "rust"}),
                         f"{missing}{how}. To run the Python version, set {ASKED}=python\n")
            # Nothing can remember it here, and a relative TEMP would lead into the current directory.
            again = f"{missing}, so the Python version runs{how}\n".encode()
            cwd = Path(self.temporary())
            (cwd / "relative").mkdir()
            for place in (str(cwd / "absent"), "relative", "."):
                with self.subTest(place):
                    for _ in range(2):
                        self.ran_python(self.run_entry(TEMP=place, cwd=cwd), stderr=again)
            self.assertEqual([path.name for path in cwd.rglob("*")], ["relative"])

        def test_a_tool_for_other_systems_has_no_damaged_executable(self):
            self.write(self.release, b"{}\n")
            self.write(self.executable, None)
            self.write(self.plugin / "src" / RUST / "Cargo.toml", b'[package.metadata.native]\nsystems = ["linux"]\n')
            missing = f"{RUST}: this tool is only for Linux and has no executable for Windows"
            said = f"{missing}, so the Python version runs. This is said once\n".encode()
            self.ran_python(self.run_entry(TEMP=self.temporary()), stderr=said)
            self.refused(self.run_entry(**{ASKED: "rust"}),
                         f"{missing}. To run the Python version, set {ASKED}=python\n")

        def test_what_is_missing_for_python_is_said(self):
            self.write(self.executable, None)
            nowhere = [self.system]
            self.refused(self.run_entry(path=nowhere), f"{RUST}: there is no working executable for Windows, and "
                         "python.exe is not on PATH to run the Python version\n")
            self.refused(self.run_entry(path=nowhere, **{ASKED: "python"}), f"{RUST}: python.exe is not on PATH\n")
            self.write(self.reference, None)
            self.refused(self.run_entry(**{ASKED: "python"}), f"{RUST}: the Python version is not in this copy\n")
            done = self.run_entry(**{ASKED: "rust"})
            self.refused(done, "there is no working executable for Windows")
            self.assertNotIn(ASKED.encode(), done.stderr)

        def test_a_clone_compares_the_executable_with_the_source(self):
            git = self.plugin / ".git"
            self.write(git, None)
            seen = Path(self.temporary()) / "seen"
            self.write(self.plugin / "src" / "native" / "build.py",
                       b"import json, os, sys\n"
                       b"json.dump([sys.argv[1:], sys.flags.isolated, sys.flags.no_site], open(os.environ['STUB_SEEN'], 'w'))\n"
                       b"print('said by the check')\n"
                       b"sys.exit(int(os.environ['STUB_CHECK']))\n")
            # A worktree has a file in place of the directory.
            for kind, create in (("directory", git.mkdir), ("file", lambda: git.write_bytes(b"gitdir: elsewhere\n"))):
                with self.subTest(kind):
                    create()
                    done = self.run_entry(STUB_SEEN=str(seen), STUB_CHECK="0")
                    self.ran_native(done, stderr=b"said by the check\r\n")
                    self.assertEqual(json.loads(seen.read_text()),
                                     [["--check", "--target", "windows-amd64", RUST], 1, 1])
                    for status in ("1", "2", "3", "255"):
                        done = self.run_entry(STUB_SEEN=str(seen), STUB_CHECK=status)
                        self.assertEqual((done.returncode, done.stdout, done.stderr),
                                         (127, b"", b"said by the check\r\n"), status)
                if git.is_dir():
                    git.rmdir()
            self.refused(self.run_entry(path=[self.system]), f"{RUST}: python.exe is not on PATH\n")
            seen.unlink()
            self.ran_python(self.run_entry(**{ASKED: "python"}, STUB_SEEN=str(seen), STUB_CHECK="1"))
            self.assertFalse(seen.exists())

        def test_nothing_is_taken_from_the_current_directory(self):
            cwd = Path(self.temporary())
            planted = cwd / "native" / "windows-amd64"
            planted.mkdir(parents=True)
            interpreter(planted, f"{RUST}.exe")
            interpreter(cwd, "python.exe")
            (cwd / RUST).write_bytes(b"#!/bin/sh\necho planted\n")
            self.ran_native(self.run_entry(cwd=cwd))
            self.write(self.executable, None)
            self.refused(self.run_entry(cwd=cwd, path=["", "."], TEMP=self.temporary()),
                         "python.exe is not on PATH to run the Python version")

        def test_ending_the_program_ends_the_executable(self):
            process, identifiers, refused = self.started([str(self.program), str(self.stub)])
            ended = [self.opened(identifier) for identifier in identifiers]
            process.kill()
            process.wait(60)
            self.assertEqual([wait(20_000) for wait in ended], [True] * len(ended),
                             "the executable or what it started went on")
            self.assertEqual(refused, 5, "a process could be started outside of the job")

        def test_ctrl_c_reaches_the_executable(self):
            process, _, _ = self.started([str(self.program), str(self.stub)], creationflags=subprocess.CREATE_NO_WINDOW)
            subprocess.run([sys.executable, "-c", CTRL_C, str(process.pid)], check=True, timeout=60)
            self.assertEqual(process.wait(60), 6)

        def test_ctrl_break_gives_the_status_of_the_executable(self):
            self.console()
            process, _, _ = self.started([str(self.program), str(self.stub)],
                                         creationflags=subprocess.CREATE_NEW_PROCESS_GROUP)
            process.send_signal(signal.CTRL_BREAK_EVENT)
            self.assertEqual(process.wait(60), 5)


if __name__ == "__main__":
    unittest.main()
