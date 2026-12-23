"""Tests for release.py. They need only Git.

  python3 -m unittest discover -s src/release/tests
"""
import hashlib
import json
import subprocess
import sys
import unittest

from repositories import RELEASE, ROOT, Repositories


class Release(Repositories):
    def test_tree(self):
        result = self.release("0.2.0")
        listed = self.git("ls-tree", "-r", "-z", "main", cwd=self.dist).split("\0")
        modes = {entry.split("\t")[1]: entry.split(" ")[0] for entry in listed if entry}
        self.assertEqual(modes, {**dict.fromkeys(("README.md", *("plugin/" + name for name in (
            ".claude-plugin/plugin.json", ".codex-plugin/plugin.json", ".gitattributes", "LICENSE", "README.md", "SHA256SUMS", "bin/tool.cmd", "bin/native/release.json",
            "skills/é a/SKILL.md", "src/go-inspect/THIRD-PARTY-NOTICES", "src/go-inspect/build.py", "src/go-inspect/main.txt"))), "100644"),
            **dict.fromkeys(("plugin/bin/tool", "plugin/bin/native/linux-amd64/go-inspect",
                             "plugin/bin/native/windows-amd64/go-inspect.exe"), "100755")})
        record = json.loads(self.published("plugin/bin/native/release.json"))
        self.assertEqual((record["version"], record["commit"]), ("0.2.0", self.git("rev-parse", "HEAD")))
        manifest = json.loads(self.published("plugin/.claude-plugin/plugin.json"))
        self.assertEqual(manifest.pop("version"), "0.2.0")
        self.assertEqual(json.loads(self.published("plugin/.codex-plugin/plugin.json")), manifest)
        for name, entry in record["executables"].items():
            self.assertEqual(entry["sha256"], hashlib.sha256(self.published(f"plugin/bin/native/{name}")).hexdigest())
            self.assertEqual(entry["notices"], ["src/go-inspect/THIRD-PARTY-NOTICES"])
        sums = self.published("plugin/SHA256SUMS")
        self.assertEqual(result["sums"], hashlib.sha256(sums).hexdigest())
        self.assertEqual({row.split("  ", 1)[1]: row.split("  ", 1)[0] for row in sums.decode().splitlines()},
                         {name.removeprefix("plugin/"): hashlib.sha256(self.published(name)).hexdigest()
                          for name in modes if name not in ("README.md", "plugin/SHA256SUMS")})

    def test_same_tree_from_other_settings(self):
        first = self.release("0.2.0")
        other = self.dir / "other.git"
        self.git("init", "-q", "--bare", str(other), cwd=self.dir)
        files = {"hooks/post-checkout": "#!/bin/sh\necho changed > LICENSE\n", "attributes": "* text eol=crlf\n",
                 "template/info/attributes": "* text eol=crlf\n"}
        for name, content in files.items():
            (self.dir / name).parent.mkdir(parents=True, exist_ok=True)
            (self.dir / name).write_text(content)
        (self.dir / "hooks" / "post-checkout").chmod(0o755)
        for setting in ("core.autocrlf=false", "core.eol=crlf", f"core.attributesFile={self.dir.as_posix()}/attributes",
                        f"core.hooksPath={self.dir.as_posix()}/hooks", f"init.templateDir={self.dir.as_posix()}/template"):
            self.git("config", "--global", *setting.split("=", 1))
        (self.source / "bin" / "tool").write_text("not committed")
        (self.source / ".git" / "info").mkdir(exist_ok=True)
        (self.source / ".git" / "info" / "attributes").write_text("* text eol=crlf\n")
        second = self.release("0.2.0", other)
        self.assertEqual((first["tree"], first["sums"]), (second["tree"], second["sums"]))
        self.assertIn(b"@tool\r\n", self.published("plugin/bin/tool.cmd"))

    def test_history_is_linear_and_versions_grow(self):
        first = self.release("0.9.0")
        for version in ("0.9.0", "0.8.1", "1.0", "01.0.0", "1.0.0-beta"):
            self.assertNotEqual(self.run_tool("release.py", "--version", version, "--dist", str(self.dist)).returncode, 0, version)
        self.git("rm", "-q", "LICENSE")
        self.git("commit", "-qm", "remove a file")
        second = self.release("0.10.0")
        self.assertNotIn("plugin/LICENSE", self.git("ls-tree", "-r", "--name-only", "main", cwd=self.dist).splitlines())
        self.assertEqual(self.git("rev-parse", second["sha"] + "^", cwd=self.dist), first["sha"])

    def test_refuses_what_it_cannot_describe(self):
        native = self.dir / "native"
        names = ["linux-amd64/go-inspect", "windows-amd64/go-inspect.exe", "linux-amd64/unknown"]
        for name in names:
            (native / name).parent.mkdir(parents=True, exist_ok=True)
            (native / name).write_bytes(b"x")
        command = ("release.py", "--version", "0.2.0", "--dist", str(self.dist), "--native", str(native))
        self.assertIn("without an entry in NOTICES ['linux-amd64/unknown']", self.run_tool(*command).stderr)
        (native / names[2]).unlink()
        (native / names[1]).unlink()
        self.assertIn("missing executables ['windows-amd64/go-inspect.exe']", self.run_tool(*command).stderr)
        (native / names[1]).write_bytes(b"x")
        self.git("rm", "-q", "src/go-inspect/THIRD-PARTY-NOTICES")
        self.git("commit", "-qm", "no notices")
        self.assertIn("THIRD-PARTY-NOTICES has to be in the plugin", self.run_tool(*command).stderr)
        self.git("update-index", "--add", "--cacheinfo", f"120000,{self.git('rev-parse', 'HEAD:LICENSE')},bin/link")
        self.git("commit", "-qm", "a link")
        self.assertIn("'bin/link' is a link", self.run_tool(*command).stderr)
        self.assertIn("has to be a bare clone", self.run_tool("release.py", "--version", "0.2.0", "--dist", str(self.source)).stderr)


class ThisRepository(Repositories):
    def test_release(self):
        native = self.dir / "native"
        for name in ("linux-amd64/go-inspect", "windows-amd64/go-inspect.exe"):
            (native / name).parent.mkdir(parents=True)
            (native / name).write_bytes(name.encode())
        p = subprocess.run([sys.executable, str(RELEASE / "release.py"), "--version", "0.2.0", "--dist", str(self.dist),
                            "--native", str(native)],
                           env={k: v for k, v in self.env.items() if k != "GIT_CONFIG_GLOBAL"} | {
                               "GIT_COMMITTER_NAME": "test", "GIT_COMMITTER_EMAIL": "test@example.invalid"}, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        names = {row.split("  ", 1)[1] for row in self.published("plugin/SHA256SUMS").decode().splitlines()}
        self.assertFalse([name for name in names if name.startswith(("tests/", ".github/", "src/release/", "src/bpl-xref/tests/"))])
        tracked = subprocess.run(["git", "ls-tree", "-r", "--name-only", "-z", "HEAD", "bin", "skills", "ghidra_scripts", "LICENSE"],
                                 cwd=ROOT, check=True, capture_output=True).stdout.decode().split("\0")[:-1]
        self.assertLessEqual(set(tracked), names)


if __name__ == "__main__":
    unittest.main()
