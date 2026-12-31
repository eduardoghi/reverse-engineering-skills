"""The .cmd wrappers in bin take python and bash from PATH, never from the current directory.

On Windows each wrapper runs from a directory full of planted programs, next to a stub of its script, so
nothing of the tool itself runs. Elsewhere only the text of the wrappers is checked.
"""

import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
import venv
from pathlib import Path

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
BIN = Path(__file__).resolve().parent.parent / "bin"
EXAMPLE = Path(__file__).resolve().parent / "fixtures" / "native" / "example" / "bin" / "example-tool"
# The default backend of a tool in Rust, unless it is listed here, as one that goes back to Python would be.
DEFAULT, OTHER_DEFAULTS = "rust-or-python", {}
SPEC = importlib.util.spec_from_file_location("native_build", BIN.parent / "src" / "native" / "build.py")
native_build = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(native_build)


def in_rust(name):
    """Whether the wrapper is the launcher of a tool in Rust, which finds Python by the rules of src/native."""
    return b"native_tool=" in (BIN / f"{name}.cmd").read_bytes()


WRAPPERS = {name: "python" for name in ("bpl-xref", "go-inspect", "hsp-unpack", "inno-unpack", "kismet-trace",
                                        "nsis-script", "pe-emu", "ue-locres", "ue-save")}
WRAPPERS["java-decompile"] = "bash"
WRAPPERS = {name: interpreter for name, interpreter in WRAPPERS.items() if not in_rust(name)}

TEXT = """\
@rem cmd looks first in the current directory, which can be under analysis.
@setlocal EnableExtensions EnableDelayedExpansion
@set "NoDefaultCurrentDirectoryInExePath=1"
@rem With the variable, a PATH starting with ; finds nothing.
@if "!PATH:~0,1!"==";" set "PATH=%SystemRoot%!PATH!"
@setlocal DisableDelayedExpansion
@rem Outside a subroutine, a name in quotes gives the current folder.
@call :here
@goto run
:here
@set "wrapper_bin=%~dp0"
@exit /b
:run
@{interpreter} "%wrapper_bin%{name}" %*
"""


class Text(unittest.TestCase):
    def test_every_wrapper_has_the_same_text(self):
        self.assertEqual(sorted(path.stem for path in BIN.glob("*.cmd") if not in_rust(path.stem)), sorted(WRAPPERS))
        for name, interpreter in WRAPPERS.items():
            with self.subTest(name):
                text = TEXT.format(interpreter=interpreter, name=name).replace("\n", "\r\n")
                self.assertEqual((BIN / f"{name}.cmd").read_bytes(), text.encode("ascii"))
                # In a file with LF, as one downloaded on its own, cmd reads 512 bytes at a time to find a label
                # and misses one that is cut in two.
                self.assertLessEqual(len(text), 512)

    def test_a_tool_in_rust_has_the_launchers_of_the_example(self):
        """tests/native_example.py tests those launchers. Only the names and the default backend differ."""
        launchers = [path for path in BIN.glob("*.cmd") if in_rust(path.stem)]
        launchers += [path for path in BIN.iterdir()
                      if path.is_file() and not path.suffix and b"/src/native/launch.sh" in path.read_bytes()]
        # The sh launcher is for Linux and macOS and the .cmd one for Windows. A tool with an executable for Windows
        # needs both, or one system runs a script that was written for the other, and a tool without one has no .cmd.
        systems = {name: tool.systems for tool in native_build.tools().values() for name in tool.bins}
        for name in sorted({path.stem for path in launchers}):
            with self.subTest(name):
                self.assertIn(BIN / name, launchers)
                cmd = BIN / f"{name}.cmd"
                if "windows" in systems[name]:
                    self.assertIn(cmd, launchers)
                else:
                    self.assertFalse(cmd.exists(), f"{cmd.name}, and there is no executable for Windows")
        for path in launchers:
            with self.subTest(path.name):
                name, default = path.stem, OTHER_DEFAULTS.get(path.stem, DEFAULT)
                expected = EXAMPLE.with_name(EXAMPLE.name + path.suffix).read_bytes()
                expected = expected.replace(b"launch example-tool rust ", f"launch example-tool {default} ".encode())
                expected = expected.replace(b'native_default=rust"', f'native_default={default}"'.encode())
                expected = expected.replace(b"EXAMPLE_TOOL", name.upper().replace("-", "_").encode())
                self.assertEqual(path.read_bytes(), expected.replace(b"example-tool", name.encode()))


if os.name == "nt":
    VARIABLE = "NoDefaultCurrentDirectoryInExePath"
    # A script, and the stub bash, print the script that was asked for and its arguments.
    STUB = """import json, os, sys
print(json.dumps([sys.argv[0], sys.argv[1:]]))
sys.exit(int(os.environ.get("STUB_STATUS", "7")))
"""
    BASH_STUB = """import json, os, sys
print(json.dumps([sys.argv[1], sys.argv[2:]]))
sys.exit(int(os.environ.get("STUB_STATUS", "7")))
"""
    PLANTED_BATCH = "@echo PLANTED %~nx0\r\n@exit /b 0\r\n"

    class Windows(unittest.TestCase):
        @classmethod
        def setUpClass(cls):
            cls.directory = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.directory.cleanup)
            root = Path(cls.directory.name)
            cls.system = Path(os.environ["SystemRoot"]) / "System32"
            cls.shell = os.environ["COMSPEC"]

            cls.bin = root / "check out é" / "bin"
            cls.bin.mkdir(parents=True)
            for name in WRAPPERS:
                shutil.copyfile(BIN / f"{name}.cmd", cls.bin / f"{name}.cmd")
                (cls.bin / name).write_text(STUB, encoding="utf-8")

            # A real python.exe in a directory with spaces, and a python.bat in another, as a version manager
            # has. bash is a batch file in both, because a copy of an .exe can't stand for it.
            venv.EnvBuilder().create(root / "a real python")
            cls.legit = {"python.exe": root / "a real python" / "Scripts", "python.bat": root / "a python.bat"}
            cls.legit["python.bat"].mkdir()
            cls.batch(cls.legit["python.bat"] / "python.bat", f'@"{sys.executable}" %*\r\n')
            for directory in cls.legit.values():
                (directory / "bash_stub.py").write_text(BASH_STUB, encoding="utf-8")
                cls.batch(directory / "bash.bat", f'@"{sys.executable}" "%~dp0bash_stub.py" %*\r\n')

            # Two of the wrappers with LF, and in a directory with the characters that cmd treats in its own way.
            cls.copies = {"LF": root / "lf", "special characters": root / "100% a&b (c) ^d !e"}
            for kind, directory in cls.copies.items():
                directory.mkdir()
                for name in ("bpl-xref", "java-decompile"):
                    text = (BIN / f"{name}.cmd").read_bytes()
                    (directory / f"{name}.cmd").write_bytes(text.replace(b"\r\n", b"\n") if kind == "LF" else text)
                    (directory / name).write_text(STUB, encoding="utf-8")

            # The directories under analysis. One has programs, which cmd takes before batch files, and the
            # other batch files. Both have scripts with the names of the tools, which would run if a wrapper
            # took the current directory for its own.
            cls.planted = {"programs": root / "programs", "batch files": root / "batch files"}
            for kind, directory in cls.planted.items():
                directory.mkdir()
                for name in WRAPPERS:
                    (directory / name).write_text('print("PLANTED script")\n', encoding="utf-8")
                for interpreter in ("python", "bash"):
                    if kind == "programs":
                        for suffix in (".exe", ".com"):
                            shutil.copyfile(cls.system / "hostname.exe", directory / (interpreter + suffix))
                    else:
                        for suffix in (".bat", ".cmd"):
                            cls.batch(directory / (interpreter + suffix), PLANTED_BATCH)

        @staticmethod
        def batch(path, text):
            path.write_bytes(text.encode("oem"))

        def run_in(self, directory, command, legit, *, first=(), wrappers=None, shell=False, **environment):
            """Run `command` from `directory` with `first`, `legit` and the wrappers on PATH. `legit` can be None."""
            env = {key: value for key, value in os.environ.items()
                   if key.upper() not in (VARIABLE.upper(), "PATH", "PATHEXT", "STUB_STATUS")}
            interpreters = [str(self.legit[legit])] if legit else []
            env["PATH"] = os.pathsep.join([*first, *interpreters, str(wrappers or self.bin), str(self.system)])
            env["PATHEXT"] = ".COM;.EXE;.BAT;.CMD"
            env.update(environment)
            done = subprocess.run(command, cwd=directory, env=env, capture_output=True, encoding="utf-8",
                                  errors="replace", stdin=subprocess.DEVNULL, timeout=120, shell=shell)
            report = (f"\ncommand: {command}\ncurrent directory: {directory}\nPATH: {env['PATH']}\n"
                      f"exit status: {done.returncode}\nstdout: {done.stdout!r}\nstderr: {done.stderr!r}")
            return done, report

        def command_line(self, line, options="/d"):
            return f'"{self.shell}" {options} /s /c "{line}"'

        def answer(self, done, report):
            """The script and the arguments that the interpreter from PATH got."""
            try:
                script, arguments = json.loads(done.stdout)
            except ValueError:
                self.fail("the interpreter from PATH did not run" + report)
            return script, arguments

        def test_cmd_reads_the_variable_that_the_running_batch_sets(self):
            """The wrappers rest on this. The first run shows that the planted file runs without the line."""
            for set_line, planted in (("", True), (f'@set "{VARIABLE}=1"\r\n', False)):
                probe = self.bin / f"probe {planted}.cmd"
                self.batch(probe, f'@setlocal\r\n{set_line}@python "%~dp0bpl-xref"\r\n')
                for kind, directory in self.planted.items():
                    with self.subTest(planted=kind, variable=not planted):
                        done, report = self.run_in(directory, self.command_line(f'"{probe}"'), "python.bat")
                        if planted:
                            self.assertNotEqual(done.returncode, 7, "without the variable cmd was expected to run "
                                                                    "the planted file" + report)
                        else:
                            self.assertEqual(done.returncode, 7, f"cmd did not read {VARIABLE} set by the batch that "
                                                                 "was running, so the wrappers need to search PATH "
                                                                 "themselves" + report)

        def test_nothing_runs_from_the_current_directory(self):
            for kind, directory in self.planted.items():
                for legit in self.legit:
                    for name in WRAPPERS:
                        wrapper = self.bin / f"{name}.cmd"
                        for how, command in (
                                ("by name", self.command_line(f"{name} one")),
                                ("by name in quotes", self.command_line(f'"{name}" one')),
                                ("by path through cmd", self.command_line(f'"{wrapper}" one')),
                                ("by path", [str(wrapper), "one"])):
                            with self.subTest(planted=kind, path=legit, tool=name, how=how):
                                done, report = self.run_in(directory, command, legit)
                                script, arguments = self.answer(done, report)
                                self.assertTrue(os.path.samefile(script, self.bin / name),
                                                f"another script ran: {script}" + report)
                                self.assertEqual((done.returncode, arguments), (7, ["one"]), report)

        def test_nor_in_less_common_calls(self):
            calls, chains = self.bin.parent / "calls.bat", self.bin.parent / "chains.bat"
            self.batch(calls, "@call bpl-xref one\r\n@exit /b %errorlevel%\r\n")
            self.batch(chains, "@bpl-xref one\r\n")
            quoted, special = '"bpl-xref" one', self.copies["special characters"]
            no_python = self.bin.parent / "no python here"
            quotes = self.bin.parent / "Program Files (x86)"
            no_python.mkdir(exist_ok=True)
            quotes.mkdir(exist_ok=True)
            in_quotes = f'"{quotes}"'
            cases = {
                "an empty entry at the start of PATH": (self.command_line(quoted), {"first": [""]}),
                "two empty entries at the start of PATH": (self.command_line(quoted), {"first": ["", ""]}),
                "an empty entry in the middle of PATH": (self.command_line(quoted), {"first": [str(no_python), ""]}),
                "a directory in quotes first in PATH": (self.command_line(quoted), {"first": [in_quotes]}),
                "an empty entry, then a directory in quotes": (self.command_line(quoted), {"first": ["", in_quotes]}),
                "command extensions off": (self.command_line(quoted, "/d /e:off"), {}),
                "delayed expansion on": (self.command_line(quoted, "/d /v:on"), {"wrappers": special}),
                "call in another batch file": (self.command_line(f'"{calls}"'), {}),
                "no call in another batch file": (self.command_line(f'"{chains}"'), {}),
                "the shell of another program": ("bpl-xref one", {"shell": True}),
                "special characters, by path": (self.command_line(f'"{special / "bpl-xref.cmd"}" one'), {})}
            for kind, directory in self.copies.items():
                cases[f"{kind}, by name in quotes"] = (self.command_line(quoted), {"wrappers": directory})
                cases[f"{kind}, bash"] = (self.command_line("java-decompile one"), {"wrappers": directory})
            for how, (command, options) in cases.items():
                for kind, directory in self.planted.items():
                    for legit in self.legit:
                        with self.subTest(how, planted=kind, path=legit):
                            done, report = self.run_in(directory, command, legit, **options)
                            arguments = self.answer(done, report)[1]
                            self.assertEqual((done.returncode, arguments), (7, ["one"]), report)

        def test_the_characters_of_path_reach_the_interpreter(self):
            """With an empty first entry the wrapper writes PATH again. The only interpreters here are in a directory
            whose name would be lost by a line that expands it the wrong way."""
            odd = self.bin.parent / "a!b & c^d (e)"
            odd.mkdir(exist_ok=True)
            for suffix in (".bat", "_stub.py"):
                shutil.copyfile(self.legit["python.bat"] / f"bash{suffix}", odd / f"bash{suffix}")
            shutil.copyfile(self.legit["python.bat"] / "python.bat", odd / "python.bat")
            for name in ("bpl-xref", "java-decompile"):
                for how, first in (("first", [str(odd)]), ("after an empty entry", ["", str(odd)]),
                                   ("in quotes after an empty entry", ["", f'"{odd}"'])):
                    for kind, directory in self.planted.items():
                        with self.subTest(how, tool=name, planted=kind):
                            command = self.command_line(f'"{self.bin / name}.cmd" one')
                            done, report = self.run_in(directory, command, None, first=first)
                            arguments = self.answer(done, report)[1]
                            self.assertEqual((done.returncode, arguments), (7, ["one"]), report)

        def test_nothing_stays_in_the_batch_file_that_calls_a_wrapper(self):
            caller = self.bin.parent / "caller.bat"
            self.batch(caller, f"@call bpl-xref >nul\r\n@echo [%wrapper_bin%%{VARIABLE}%]%PATH:~0,1%\r\n")
            for legit in self.legit:
                with self.subTest(legit):
                    command = self.command_line(f'"{caller}"')
                    done, report = self.run_in(self.bin.parent, command, legit, first=[""])
                    self.assertEqual(done.stdout.strip(), "[];", report)

        def test_the_arguments_arrive_as_without_the_extra_lines(self):
            given = ["", "two words", "Olá", "100%", "a%b%c", "x^y", "x ^ y", "a!b", "x & y", 'say "hi"', "(a)",
                     "back\\slash\\", "a=b,c;d", "--opt=C:\\a b\\c"]
            for name, interpreter in WRAPPERS.items():
                reference = self.bin / f"{name}.reference.cmd"
                self.batch(reference, f'@{interpreter} "%~dp0{name}" %*\r\n')
                for legit in self.legit:
                    with self.subTest(tool=name, path=legit):
                        answers = []
                        for wrapper in (reference, self.bin / f"{name}.cmd"):
                            done, report = self.run_in(self.bin.parent, [str(wrapper), *given], legit)
                            answers.append((done.returncode, self.answer(done, report)[1]))
                        self.assertEqual(answers[1], answers[0], report)

        def test_the_status_reaches_the_operators_of_cmd(self):
            for name in WRAPPERS:
                for status, word in (("0", "worked"), ("3", "failed")):
                    for legit in self.legit:
                        with self.subTest(tool=name, status=status, path=legit):
                            command = self.command_line(f'"{self.bin / name}.cmd" && echo worked || echo failed')
                            done, report = self.run_in(self.bin.parent, command, legit, STUB_STATUS=status)
                            self.assertEqual(done.stdout.split()[-1:], [word], report)


if __name__ == "__main__":
    unittest.main()
