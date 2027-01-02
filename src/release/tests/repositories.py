"""A small plugin and local repositories in place of the published ones, for the tests in this directory."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

RELEASE = Path(__file__).resolve().parent.parent
ROOT = RELEASE.parent.parent
URL = "https://github.com/someone/plugin-dist.git"
MARKETPLACE = ".claude-plugin/marketplace.json"
BUILD = """\
import sys
from pathlib import Path
options = sys.argv[1:]
out = Path(options[options.index("--out") + 1])
code = Path(__file__).with_name("main.txt").read_bytes()
for target in [options[i + 1] for i, option in enumerate(options) if option == "--target"]:
    path = out / target.replace("/", "-") / ("go-inspect.exe" if "windows" in target else "go-inspect")
    path.parent.mkdir(parents=True)
    path.write_bytes(target.encode() + b" " + code)
"""
SUITE = """\
import sys
from pathlib import Path
root = Path(__file__).resolve().parent.parent
sys.exit(b"broken" in (root / "bin/native/linux-amd64/go-inspect").read_bytes())
"""
# In place of the container, a copy of what each tool has in main.rs.
DOCKER = """\
#!{python}
import os, sys, time
from pathlib import Path
with open(os.environ["DOCKER_CALLS"], "a") as calls:
    print(*sys.argv[1:], file=calls)
if sys.argv[1] == "kill" or "DOCKER_WAITS" in os.environ:
    # Longer than subprocess.run waits for a command that was interrupted, or until the test interrupts it.
    time.sleep(1 if sys.argv[1] == "kill" else 60)
    sys.exit()
mounts = dict(reversed(option.split(",")[1:3]) for option in sys.argv if option.startswith("type=bind"))
source, work = (Path(mounts["target=" + name].removeprefix("source=")) for name in ("/source", "/work"))
step, *tools = sys.argv[sys.argv.index("--inside") + 1:]
if step == "compile":
    for name in tools:
        # entry only runs on Windows.
        for target, suffix in (("linux-amd64", ""), ("windows-amd64", ".exe"))[name == "entry":]:
            path = work / "out" / target / (name + suffix)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((source / "src" / name / "main.rs").read_bytes())
    (work / "out" / "licenses").mkdir()
    (work / "out" / "licenses" / "rust-library.html").write_text("Rust")
sys.exit(int(os.environ.get("DOCKER_STATUS", 0)))
"""
# A tool in Rust whose launcher is in bin/, and one that the plugin doesn't run yet.
CRATE = '[package]\nname = "{0}"\n[package.metadata.native]\ntests = ["test_{0}"]\n'
TOOLS = {
    "src/ue-thing/Cargo.toml": CRATE.format("ue-thing"), "src/ue-thing/main.rs": "one\n",
    "src/ue-thing/rust-toolchain.toml": (ROOT / "src/ue-locres/rust-toolchain.toml").read_text("utf-8"),
    "src/ue-thing/reference/ue-thing": "python\n", "src/ue-thing/THIRD-PARTY-NOTICES": "a crate\n",
    "bin/ue-thing": ". $bin/../src/native/launch.sh\n", "bin/ue-thing.cmd": "launcher\n",
    "src/new-thing/Cargo.toml": CRATE.format("new-thing"), "bin/new-thing": "python\n",
    # The program that starts the tools on Windows.
    "src/entry/Cargo.toml": CRATE.format("entry") + 'systems = ["windows"]\nstarts = ["tool", "ue-thing"]\n',
    "src/entry/main.rs": "entry\n", "src/entry/THIRD-PARTY-NOTICES": "no crate\n",
    "src/entry/rust-toolchain.toml": (ROOT / "src/entry/rust-toolchain.toml").read_text("utf-8"),
    "src/native/notices/rust-library-crates": "crates\n", "src/native/notices/gcc-runtime": "GCC\n",
    "src/native/notices/glibc-startup": "glibc\n", "src/native/notices/mingw-w64-runtime": "mingw-w64\n",
    "src/native/suite.py": """\
import os, sys
from pathlib import Path
name, _, launcher = sys.argv[1:]
print("suite", name, Path(launcher).name, os.environ["UE_THING_BACKEND"], flush=True)
sys.exit("broken" in Path("bin/native/linux-amd64", name).read_text())
""",
}
PLUGIN = {
    ".claude-plugin/plugin.json": json.dumps({"name": "plugin", "repository": "https://example.invalid/plugin", "version": "0.1.0"}),
    MARKETPLACE: json.dumps({"name": "market", "plugins": [{"name": "plugin", "source": "./"}]}, indent=4) + "\n",
    ".gitattributes": "*.cmd text eol=crlf\n*.txt text\n", ".gitignore": "bin/native/\n", ".github/workflows/ci.yml": "x\n",
    "LICENSE": "MIT\n", "README.md": "plugin\n", "bin/tool": "#!/bin/sh\n", "bin/tool.cmd": "@tool\n", "skills/é a/SKILL.md": "a\n",
    "skills/é a/run.cmd": "@tool\n",
    "src/go-inspect/build.py": BUILD, "src/go-inspect/main.txt": "one\n", "src/go-inspect/THIRD-PARTY-NOTICES": "Go\n",
    "src/other/tests/data": "x\n", "requirements-test.txt": "x\n", "tests/run_ci.py": SUITE,
}


class Repositories(unittest.TestCase):
    """A source repository whose HEAD is what GitHub checks out for a pull request, and the published one."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(directory.cleanup)
        self.dir = Path(directory.name).resolve()
        self.source, self.dist = self.dir / "source", self.dir / "dist.git"
        config = self.dir / "gitconfig"
        # autocrlf is on, as Git for Windows sets it.
        config.write_text(f'[url "{self.dist.as_uri()}"]\n\tinsteadOf = {URL}\n[core]\n\tautocrlf = true\n\tsafecrlf = false\n'
                          "[user]\n\tname = test\n\temail = test@example.invalid\n[init]\n\tdefaultBranch = main\n")
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT")}
        self.env.update(GIT_CONFIG_GLOBAL=str(config), GIT_CONFIG_NOSYSTEM="1", GIT_DEFAULT_HASH="sha1", PYTHONDONTWRITEBYTECODE="1")
        self.git("init", "-q", str(self.source), cwd=self.dir)
        self.git("init", "-q", "--bare", str(self.dist), cwd=self.dir)
        shutil.copytree(RELEASE, self.source / "src" / "release", ignore=shutil.ignore_patterns("__pycache__"))
        (self.source / "src" / "native").mkdir()
        shutil.copyfile(ROOT / "src" / "native" / "build.py", self.source / "src" / "native" / "build.py")
        self.commit(PLUGIN)
        self.git("update-index", "--chmod=+x", "bin/tool")
        self.git("commit", "-qm", "mode")

    def use_tools(self):
        """Add the tools in Rust to the source, and something in place of Docker."""
        self.commit(TOOLS)
        docker = self.dir / "fake" / "docker"
        docker.parent.mkdir()
        docker.write_text(DOCKER.format(python=sys.executable))
        docker.chmod(0o755)
        self.env.update(PATH=f"{docker.parent}{os.pathsep}{self.env['PATH']}", DOCKER_CALLS=str(self.dir / "calls"))

    def git(self, *args, cwd=None):
        return subprocess.run(["git", *args], cwd=cwd or self.source, env=self.env, check=True, capture_output=True).stdout.decode().strip()

    def commit(self, files, message="change", cwd=None):
        cwd = cwd or self.source
        for path, content in files.items():
            (cwd / path).parent.mkdir(parents=True, exist_ok=True)
            (cwd / path).write_bytes(content if isinstance(content, bytes) else content.encode())
        self.git("add", "-A", "-f", ".", cwd=cwd)
        self.git("commit", "-q", "--allow-empty", "-m", message, cwd=cwd)
        return self.git("rev-parse", "HEAD", cwd=cwd)

    def run_tool(self, name, *args):
        return subprocess.run([sys.executable, str(self.source / "src" / "release" / name), *args], cwd=self.dir, env=self.env,
                              capture_output=True, text=True, encoding="utf-8")

    def release(self, version, dist=None, push=True):
        """Write a release, and with push move main to it, as the maintainer does at the end of a publication."""
        p = self.run_tool("release.py", "--version", version, "--dist", str(dist or self.dist))
        self.assertEqual(p.returncode, 0, p.stderr)
        result = dict(row.split() for row in p.stdout.splitlines())
        if push:
            self.git("update-ref", "refs/heads/main", result["sha"], cwd=dist or self.dist)
        return result

    def published(self, path, rev="main"):
        return subprocess.run(["git", "show", f"{rev}:{path}"], cwd=self.dist, env=self.env, check=True, capture_output=True).stdout
