"""Tests for release.py. They need only Git.

  python3 -m unittest discover -s src/release/tests
"""
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time
import unittest

from repositories import MARKETPLACE, RELEASE, ROOT, Repositories


class Release(Repositories):
    def test_tree(self):
        result = self.release("0.2.0")
        listed = self.git("ls-tree", "-r", "-z", "main", cwd=self.dist).split("\0")
        modes = {entry.split("\t")[1]: entry.split(" ")[0] for entry in listed if entry}
        self.assertEqual(modes, {**dict.fromkeys(("README.md", MARKETPLACE, *("plugin/" + name for name in (
            ".claude-plugin/plugin.json", ".codex-plugin/plugin.json", ".gitattributes", "LICENSE", "README.md", "SHA256SUMS", "bin/native/release.json",
            "skills/é a/SKILL.md", "skills/é a/run.cmd", "src/go-inspect/THIRD-PARTY-NOTICES", "src/go-inspect/build.py", "src/go-inspect/main.txt",
            "src/native/build.py"))), "100644"),
            **dict.fromkeys(("plugin/bin/tool", "plugin/bin/native/linux-amd64/go-inspect",
                             "plugin/bin/native/windows-amd64/go-inspect.exe"), "100755")})
        record = json.loads(self.published("plugin/bin/native/release.json"))
        self.assertEqual((record["version"], record["commit"]), ("0.2.0", self.git("rev-parse", "HEAD")))
        self.assertNotIn("image", record)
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
                          for name in modes if name.startswith("plugin/") and name != "plugin/SHA256SUMS"})

    def test_a_script_of_cmd_in_bin_is_refused(self):
        for path in ("bin/tool.cmd", "bin/Tool.BAT"):
            with self.subTest(path):
                self.commit({path: "@tool\n"})
                p = self.run_tool("release.py", "--version", "0.2.0", "--dist", str(self.dist))
                self.assertNotEqual(p.returncode, 0)
                self.assertEqual(p.stderr.splitlines()[-1], f"release: {path!r} can't be published, because a tool "
                                 "of bin/ starts on Windows through its .exe")
                self.assertEqual(self.git("for-each-ref", cwd=self.dist), "")
                self.git("rm", "-q", path)
                self.git("commit", "-qm", "without it")
        self.release("0.2.0")

    def test_marketplace_of_the_release_repository(self):
        marketplace = {"name": "market", "owner": {"name": "é"}, "plugins": [{"name": "plugin", "source": "./", "description": "a"}]}
        pinned = {"source": "git-subdir", "url": "https://example.invalid/x.git", "path": "plugin", "sha": "0" * 40}
        for version, source in (("0.2.0", "./"), ("0.3.0", pinned)):
            marketplace["plugins"][0]["source"] = source
            self.commit({MARKETPLACE: json.dumps(marketplace)})
            self.release(version)
            marketplace["plugins"][0]["source"] = "./plugin"
            self.assertEqual(self.published(MARKETPLACE).decode(), json.dumps(marketplace, indent=4, ensure_ascii=False) + "\n")
        self.assertIn(b"only holds releases", self.published("README.md"))

    def test_waits_in_the_candidate_branch(self):
        def rev(name):
            return self.git("rev-parse", name, cwd=self.dist)

        def parents(name):
            return self.git("log", "-1", "--format=%P", name, cwd=self.dist)

        # Before the first release there is no main, and an abandoned candidate is replaced.
        for version in ("0.2.0", "0.2.1"):
            sha = self.release(version, push=False)["sha"]
            self.assertEqual((rev("candidate"), parents(sha)), (sha, ""))
            self.assertEqual(self.git("for-each-ref", "--format=%(refname)", cwd=self.dist), "refs/heads/candidate")
        first = self.release("0.3.0")["sha"]
        for version in ("0.5.0", "0.4.0"):
            sha = self.release(version, push=False)["sha"]
            self.assertEqual((rev("main"), rev("candidate"), parents(sha)), (first, sha, first))

    def test_versions_grow_after_going_back(self):
        first = self.release("0.2.0")["sha"]
        self.release("0.4.0")
        back = self.git("commit-tree", "-p", "main", "-m", "back", first + "^{tree}", cwd=self.dist)
        self.git("update-ref", "refs/heads/main", back, cwd=self.dist)
        for version in ("0.3.0", "0.4.0"):
            p = self.run_tool("release.py", "--version", version, "--dist", str(self.dist))
            self.assertIn("has to be higher than 0.4.0", p.stderr)
        self.assertEqual(self.git("log", "-1", "--format=%P", self.release("0.5.0")["sha"], cwd=self.dist), back)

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
        self.assertIn(b"@tool\r\n", self.published("plugin/skills/é a/run.cmd"))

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
        self.assertIn("unknown files ['linux-amd64/unknown']", self.run_tool(*command).stderr)
        (native / names[2]).unlink()
        (native / names[1]).unlink()
        self.assertIn("missing files ['windows-amd64/go-inspect.exe']", self.run_tool(*command).stderr)
        (native / names[1]).write_bytes(b"x")
        self.git("rm", "-q", "src/go-inspect/THIRD-PARTY-NOTICES")
        self.git("commit", "-qm", "no notices")
        self.assertIn("THIRD-PARTY-NOTICES has to be in the plugin", self.run_tool(*command).stderr)
        self.git("update-index", "--add", "--cacheinfo", f"120000,{self.git('rev-parse', 'HEAD:LICENSE')},bin/link")
        self.git("commit", "-qm", "a link")
        self.assertIn("'bin/link' is a link", self.run_tool(*command).stderr)
        self.assertIn("has to be a bare clone", self.run_tool("release.py", "--version", "0.2.0", "--dist", str(self.source)).stderr)


    @unittest.skipUnless(sys.platform == "linux", "the tools in Rust of a release are built on Linux")
    def test_tools_in_rust(self):
        self.use_tools()
        self.release("0.2.0")
        record = json.loads(self.published("plugin/bin/native/release.json"))
        self.assertRegex(record["image"], "@sha256:[0-9a-f]{64}$")
        shared = ["src/ue-thing/THIRD-PARTY-NOTICES", "bin/native/licenses/rust-library.html", "src/native/notices/rust-library-crates",
                  "src/native/notices/gcc-runtime"]
        self.assertEqual({name: entry["notices"] for name, entry in record["executables"].items() if "ue-thing" in name},
                         {"linux-amd64/ue-thing": [*shared, "src/native/notices/glibc-startup"],
                          "windows-amd64/ue-thing.exe": [*shared, "src/native/notices/mingw-w64-runtime"]})
        self.assertFalse([name for name in record["executables"] if "new-thing" in name])
        self.assertEqual(self.published("plugin/bin/native/linux-amd64/ue-thing"), b"one\n")
        # The program that starts the tools goes beside each of them, with its licenses, and not to bin/native.
        notices = ["src/entry/THIRD-PARTY-NOTICES", "bin/native/licenses/rust-library.html",
                   "src/native/notices/rust-library-crates", "src/native/notices/gcc-runtime",
                   "src/native/notices/mingw-w64-runtime"]
        launcher = {"sha256": hashlib.sha256(b"entry\n").hexdigest(), "notices": notices}
        self.assertEqual(record["launchers"], {"bin/tool.exe": launcher, "bin/ue-thing.exe": launcher})
        for path in record["launchers"]:
            self.assertEqual(self.published("plugin/" + path), b"entry\n")
            self.assertEqual(self.git("ls-tree", "main", "plugin/" + path, cwd=self.dist).split(" ")[0], "100755")
        listed = self.git("ls-tree", "-r", "--name-only", "main", cwd=self.dist).splitlines()
        self.assertFalse([path for path in listed if path.endswith(("/entry.exe", ".cmd")) and path.startswith("plugin/bin/")])
        self.assertIn(f"{launcher['sha256']}  bin/ue-thing.exe\n", self.published("plugin/SHA256SUMS").decode())
        self.assertEqual(self.git("ls-tree", "main", "plugin/bin/native/licenses/rust-library.html", cwd=self.dist).split(" ")[0], "100644")
        # The launcher decides, with or without the Python code.
        self.git("rm", "-q", "src/ue-thing/reference/ue-thing")
        self.git("commit", "-qm", "no Python")
        self.release("0.2.1")
        self.assertIn("linux-amd64/ue-thing", json.loads(self.published("plugin/bin/native/release.json"))["executables"])
        self.git("rm", "-q", "src/native/notices/gcc-runtime")
        self.git("commit", "-qm", "no notices")
        self.assertIn("gcc-runtime has to be in the plugin", self.run_tool("release.py", "--version", "0.3.0", "--dist", str(self.dist)).stderr)

    @unittest.skipUnless(sys.platform == "linux", "the tools in Rust of a release are built on Linux")
    def test_an_interruption_leaves_nothing_behind(self):
        self.use_tools()
        temporary = self.dir / "temporary"
        temporary.mkdir()
        # A script that runs the tests in the background leaves it ignored, which release.py would inherit.
        self.addCleanup(signal.signal, signal.SIGINT, signal.signal(signal.SIGINT, signal.default_int_handler))
        # With its own group, which gets the signal as the one of a terminal does.
        p = subprocess.Popen([sys.executable, str(self.source / "src/release/release.py"), "--version", "0.2.0", "--dist", str(self.dist)],
                             env={**self.env, "TMPDIR": str(temporary), "DOCKER_WAITS": "1"}, start_new_session=True,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        calls = self.dir / "calls"
        while p.poll() is None and not (calls.exists() and calls.read_text()):
            time.sleep(0.05)
        os.killpg(p.pid, signal.SIGINT)
        self.assertNotEqual(p.wait(60), 0)
        self.assertRegex(calls.read_text().splitlines()[-1], "^kill release-container-.*-fetch$")
        self.assertEqual(list(temporary.iterdir()), [])


class ThisRepository(Repositories):
    def test_release(self):
        native = self.dir / "native"
        sys.path.insert(0, str(RELEASE))
        import container
        import release
        wanted = release.contents(ROOT)
        for name in {*wanted, *([container.RUST_NOTICES] if len(wanted) > 2 else [])}:
            (native / name).parent.mkdir(parents=True, exist_ok=True)
            (native / name).write_bytes(name.encode())
        p = subprocess.run([sys.executable, str(RELEASE / "release.py"), "--version", "0.2.0", "--dist", str(self.dist),
                            "--native", str(native)],
                           env={k: v for k, v in self.env.items() if k != "GIT_CONFIG_GLOBAL"} | {
                               "GIT_COMMITTER_NAME": "test", "GIT_COMMITTER_EMAIL": "test@example.invalid"}, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(json.loads(self.published(MARKETPLACE, "candidate"))["plugins"][0]["source"], "./plugin")
        names = {row.split("  ", 1)[1] for row in self.published("plugin/SHA256SUMS", "candidate").decode().splitlines()}
        self.assertFalse([name for name in names if name.startswith(("tests/", ".github/", "src/release/", "src/bpl-xref/tests/"))])
        tracked = subprocess.run(["git", "ls-tree", "-r", "--name-only", "-z", "HEAD", "bin", "skills", "ghidra_scripts", "LICENSE"],
                                 cwd=ROOT, check=True, capture_output=True).stdout.decode().split("\0")[:-1]
        self.assertLessEqual(set(tracked), names)
        self.assertFalse([name for name in names if name.startswith("bin/") and name.lower().endswith((".cmd", ".bat"))])
        # One program under the name of each tool that it starts, and the names are written here too, so that one that
        # leaves the release is missed.
        starts = [f"bin/{name}.exe" for name in (
            "bpl-xref", "go-inspect", "hsp-unpack", "inno-unpack", "java-decompile", "kismet-trace", "nsis-script",
            "pe-emu", "ue-locres", "ue-save")]
        self.assertEqual({name for name in names if re.fullmatch(r"bin/[^/]+\.exe", name)}, set(starts))
        self.assertNotIn("bin/native/windows-amd64/entry.exe", names)
        self.assertEqual({self.published("plugin/" + path, "candidate") for path in starts}, {b"windows-amd64/entry.exe"})


if __name__ == "__main__":
    unittest.main()
