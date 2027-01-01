"""Tests for go-inspect. They run its Go test suite, check that the build is reproducible, call the
launcher in bin/ and compare the JSON output with the fixtures built by the official toolchains.

They need Go (any release from 1.21 on, which fetches the toolchain pinned in src/go-inspect/go.mod)
and the executable written by `python3 src/go-inspect/build.py`.
"""
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src" / "go-inspect"
LAUNCHER = ROOT / "bin" / "go-inspect"
FIXTURES = ROOT / "tests" / "fixtures" / "go"
MANIFEST = json.loads((FIXTURES / "manifest.json").read_text(encoding="utf-8"))


def pinned():
    m = re.search(r"^toolchain (go\S+)$", (SRC / "go.mod").read_text(), re.M)
    assert m, "go.mod has no toolchain line"
    return m.group(1)


def go_env():
    env = {k: v for k, v in os.environ.items() if k not in ("GOFLAGS", "GOOS", "GOARCH", "CGO_ENABLED")}
    env.setdefault("GOTOOLCHAIN", pinned())
    return env


def run_launcher(*args):
    return subprocess.run([sys.executable, str(LAUNCHER), *args], capture_output=True, text=True,
                          encoding="utf-8")


class GoSuite(unittest.TestCase):
    def test_go_vet_and_tests(self):
        go = shutil.which("go")
        assert go, "go is not on PATH"
        for cmd in (["vet", "./..."], ["test", "-count=1", "./..."]):
            p = subprocess.run([go, *cmd], cwd=SRC, env=go_env(), capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, f"go {' '.join(cmd)}\n{p.stdout}\n{p.stderr}")

    def test_build_is_reproducible(self):
        # The executable the launcher runs must be what the current source builds to.
        go = shutil.which("go")
        assert go, "go is not on PATH"
        host = subprocess.run([go, "env", "GOHOSTOS", "GOHOSTARCH"], cwd=SRC, env=go_env(), capture_output=True,
                              text=True, check=True).stdout.split()
        exe = ROOT / "bin" / "native" / f"{host[0]}-{host[1]}" / ("go-inspect.exe" if host[0] == "windows" else "go-inspect")
        self.assertTrue(exe.is_file(), "build go-inspect first with python3 src/go-inspect/build.py")
        # Settings from outside must not reach the build. The variables are set in the environment,
        # and the same ones in the user's go environment file (go env -w), which go reads from
        # XDG_CONFIG_HOME on Linux and APPDATA on Windows. --out is relative to the current
        # directory.
        with tempfile.TemporaryDirectory() as out:
            config = Path(out) / "config"
            (config / "go").mkdir(parents=True)
            hostile = {"GOFIPS140": "latest", "GOAMD64": "v3", "GOFLAGS": "-tags=hostile", "GOEXPERIMENT": "arenas"}
            (config / "go" / "env").write_text("".join(f"{k}={v}\n" for k, v in hostile.items()))
            env = dict(go_env(), XDG_CONFIG_HOME=str(config), APPDATA=str(config), **hostile)
            p = subprocess.run([sys.executable, str(SRC / "build.py"), "--out", "relative"], env=env, cwd=out,
                               capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            fresh = Path(out) / "relative" / exe.parent.name / exe.name
            self.assertEqual(hashlib.sha256(fresh.read_bytes()).hexdigest(), hashlib.sha256(exe.read_bytes()).hexdigest(),
                             f"{exe} is stale, rebuild it with python3 src/go-inspect/build.py")

    def test_notices_are_of_the_pinned_toolchain(self):
        p = subprocess.run([sys.executable, str(SRC / "notices.py"), "--check"], capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stderr)


class Launcher(unittest.TestCase):
    def test_missing_executable(self):
        with tempfile.TemporaryDirectory() as root:
            (Path(root) / "bin").mkdir()
            copy = Path(root) / "bin" / "go-inspect"
            shutil.copyfile(LAUNCHER, copy)
            p = subprocess.run([sys.executable, str(copy), "info", "x"], capture_output=True, text=True)
            self.assertEqual(p.returncode, 2)
            self.assertIn("build.py", p.stderr)
            self.assertEqual(p.stdout, "")

    def test_through_a_link(self):
        with tempfile.TemporaryDirectory() as d:
            link = Path(d) / "go-inspect"
            link.symlink_to(LAUNCHER)
            p = subprocess.run([sys.executable, str(link), "--help"], capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stderr)

    def test_help(self):
        p = run_launcher("--help")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIn("go-inspect names", p.stdout)

    def test_cmd_wrapper(self):
        cmd = ROOT / "bin" / "go-inspect.cmd"
        self.assertTrue(cmd.read_bytes().endswith(b"\r\n"))
        if os.name != "nt":
            self.assertIn(b'"%wrapper_bin%go-inspect" %*', cmd.read_bytes())
            return
        # On Windows the wrapper is what runs when go-inspect is typed. It runs here from a checkout
        # whose path has spaces, on a file whose path has spaces too, executed directly (as a shell
        # or subprocess does through PATH) and through cmd /s /c with the command line in a second
        # pair of quotes. cmd /c "wrapper" args "arg" is not used, because cmd strips the first and
        # the last quote of such a line before it runs anything.
        exes = list((ROOT / "bin" / "native").glob("windows-*/go-inspect.exe"))
        self.assertTrue(exes, "build go-inspect first with python src/go-inspect/build.py")
        with tempfile.TemporaryDirectory() as d:
            bin_dir = Path(d) / "check out" / "bin"
            for exe in exes:
                (bin_dir / "native" / exe.parent.name).mkdir(parents=True, exist_ok=True)
                shutil.copyfile(exe, bin_dir / "native" / exe.parent.name / exe.name)
            shutil.copyfile(ROOT / "bin" / "go-inspect", bin_dir / "go-inspect")
            shutil.copyfile(cmd, bin_dir / "go-inspect.cmd")
            data = gzip.decompress((FIXTURES / "go1.20.14-linux-386-strip.gz").read_bytes())
            target = Path(d) / "arg dir" / "with space.bin"
            target.parent.mkdir()
            target.write_bytes(data)
            wrapper = bin_dir / "go-inspect.cmd"
            for how, run in (("directly", [str(wrapper), "funcs", str(target)]),
                             ("cmd /s /c", f'cmd /s /c ""{wrapper}" funcs "{target}""')):
                p = subprocess.run(run, capture_output=True)
                self.assertEqual(p.returncode, 0, (how, p.stderr))
                self.assertIn(b"\tmain.describe\t", p.stdout, how)
                self.assertNotIn(b"\r", p.stdout, how)
            p = subprocess.run([str(wrapper), "names", str(Path(d) / "arg dir" / "missing file")], capture_output=True)
            self.assertEqual(p.returncode, 3, p.stderr)


class Fixtures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.paths = {}
        for name, fx in MANIFEST["fixtures"].items():
            data = gzip.decompress((FIXTURES / (name + ".gz")).read_bytes())
            assert hashlib.sha256(data).hexdigest() == fx["sha256"], name
            path = Path(cls.tmp.name) / name
            path.write_bytes(data)
            cls.paths[name] = path

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def json_of(self, *args):
        p = run_launcher(*args)
        self.assertEqual(p.returncode, 0, p.stderr)
        return json.loads(p.stdout)

    def test_info(self):
        for name, fx in MANIFEST["fixtures"].items():
            with self.subTest(name):
                info = self.json_of("info", "--json", str(self.paths[name]))
                self.assertEqual(info["file"]["arch"], fx["goarch"])
                self.assertEqual(info["file"]["sha256"], fx["sha256"])
                bi = fx["reference"]["build_info"]
                if bi:
                    self.assertEqual(info["go_version"]["value"], bi["go_version"])
                    self.assertEqual(info["build_info"]["main"]["path"], bi["main"])
                    self.assertEqual([[d["path"], d["version"]] for d in info["build_info"]["deps"]], bi["deps"])
                else:
                    self.assertIsNone(info["build_info"])
                    self.assertTrue(info["go_version"].get("inferred") or info["go_version"]["source"].startswith("symbol"))
                if fx["reference"]["runtime_text"] and info["pclntab"]["magic"] in ("0xfffffff0", "0xfffffff1"):
                    self.assertEqual(info["text_start"]["value"], fx["reference"]["runtime_text"])

    def test_funcs_and_names(self):
        for name, fx in MANIFEST["fixtures"].items():
            with self.subTest(name):
                funcs = self.json_of("funcs", "--json", str(self.paths[name]))["functions"]
                by_va = {f["va"]: f for f in funcs}
                for va, symbol in fx["reference"]["functions"]:
                    if symbol == "runtime.text":
                        continue
                    self.assertIn(va, by_va, symbol)
                    got = by_va[va]["name"]
                    plain = re.sub(r"\[[^\]]*\]", "", symbol.removesuffix(".abi0"))
                    self.assertEqual(re.sub(r"\[[^\]]*\]", "", got), plain)
                p = run_launcher("names", str(self.paths[name]))
                self.assertEqual(p.returncode, 0, p.stderr)
                lines = p.stdout.splitlines()
                self.assertTrue(all(re.fullmatch(r"0x[0-9a-f]+ \S+", line) for line in lines))
                self.assertEqual(len(lines), sum(1 for f in funcs if f["name"]))

    def test_text_output_lines(self):
        name = "go1.20.14-linux-386-strip"
        # Bytes, so that the check sees the line endings go-inspect writes, not the translated ones.
        p = subprocess.run([sys.executable, str(LAUNCHER), "funcs", str(self.paths[name])], capture_output=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertNotIn(b"\r", p.stdout)
        line = next(l for l in p.stdout.decode().split("\n") if "\tmain.describe\t" in l)
        self.assertTrue(line.endswith("main.go:10"), line)


if __name__ == "__main__":
    unittest.main()
