"""Tests for container.py. They need neither Docker nor a network, so nothing is compiled."""
import contextlib
import hashlib
import io
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from repositories import RELEASE

sys.path.insert(0, str(RELEASE))
import container  # noqa: E402


class OnTheMachine(unittest.TestCase):
    def build(self, *answers):
        """Run a build in which docker gives these answers, and return its commands and the message of the failure."""
        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stderr(io.StringIO()), \
                mock.patch.object(container.sys, "platform", "linux"), \
                mock.patch.object(container.os, "getuid", return_value=1000, create=True), \
                mock.patch.object(container.os, "getgid", return_value=1000, create=True), \
                mock.patch.object(container.subprocess, "run", side_effect=answers) as run, self.assertRaises(SystemExit) as stop:
            container.build([container.crates.tools()["ue-locres"]], Path(directory, "out"))
        return [call.args[0] for call in run.call_args_list], str(stop.exception)

    def test_what_is_missing_is_said(self):
        self.assertIn("docker is not on PATH", self.build(FileNotFoundError())[1])
        self.assertIn("docker can't run", self.build(subprocess.CompletedProcess([], 125))[1])
        self.assertIn("the step fetch failed", self.build(subprocess.CompletedProcess([], 1))[1])

    def test_an_interruption_ends_the_container(self):
        for interruption in (KeyboardInterrupt(), SystemExit(143)):
            with self.subTest(interruption), mock.patch.object(container.subprocess, "run", side_effect=[interruption, None]) as run, \
                    mock.patch.object(container.os, "getuid", return_value=1000, create=True), \
                    mock.patch.object(container.os, "getgid", return_value=1000, create=True), self.assertRaises(type(interruption)):
                container.step("fetch", Path("work"), [])
            started, ended = (call.args[0] for call in run.call_args_list)
            self.assertEqual(ended, ["docker", "kill", started[started.index("--name") + 1]])

    def test_only_the_download_has_a_network(self):
        commands, message = self.build(subprocess.CompletedProcess([], 0), subprocess.CompletedProcess([], 1))
        self.assertIn("the step compile failed", message)
        self.assertEqual(["--network" in command for command in commands], [False, True])
        self.assertEqual(commands[1][commands[1].index("--network") + 1], "none")

    def test_the_container_only_writes_to_the_temporary_directory(self):
        command = self.build(subprocess.CompletedProcess([], 1))[0][0]
        self.assertEqual(command[command.index("--user") + 1], "1000:1000")
        mounts = [option for option in command if option.startswith("type=bind")]
        self.assertEqual([mount.endswith(",readonly") for mount in mounts], [True, False])

    def test_another_registry_has_to_have_the_same_image(self):
        self.assertIn(container.IMAGE, self.build(subprocess.CompletedProcess([], 1))[0][0])
        with mock.patch.dict(container.os.environ, {"RELEASE_IMAGE_FROM": "example.invalid/copy"}):
            command = self.build(subprocess.CompletedProcess([], 1))[0][0]
        self.assertIn("example.invalid/copy@" + container.IMAGE.split("@")[1], command)
        self.assertNotIn(container.IMAGE, command)

    def test_every_crate_pins_the_toolchain_of_the_archives(self):
        for name, tool in container.crates.tools().items():
            with self.subTest(name):
                channel = container.crates.read_toml(tool.crate / "rust-toolchain.toml")["toolchain"]["channel"]
                self.assertEqual(channel, container.RUST)
        self.assertFalse([name for name in container.ARCHIVES if f"-{container.RUST}-" not in name])
        with mock.patch.object(container, "RUST", "1.0.0"):
            self.assertIn("pins Rust", self.build()[1])


    def test_a_release_also_builds_the_program_that_starts_the_tools(self):
        self.assertNotIn("entry", container.switched(container.ROOT))
        self.assertIn("entry", container.released(container.ROOT))


class InTheContainer(unittest.TestCase):
    def install(self, digest=None):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            with tarfile.open(work / "tool-1.tar.xz", "w:xz") as archive:
                for name in ("tool-1/install.sh", "tool-1/tool/manifest.in", "tool-1/tool/bin/tool", "tool-1/tool/lib/a/b"):
                    entry = tarfile.TarInfo(name)
                    entry.size, entry.mode = len(name), 0o755
                    archive.addfile(entry, io.BytesIO(name.encode()))
            digest = digest or hashlib.sha256((work / "tool-1.tar.xz").read_bytes()).hexdigest()
            with mock.patch.object(container, "SERVER", work.as_uri()):
                container.install("tool-1", digest, work / "rust")
            return sorted(path.relative_to(work / "rust").as_posix() for path in (work / "rust").rglob("*") if path.is_file())

    def test_each_tool_is_built_for_its_systems_with_what_is_pinned(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            notices = work / "rust/share/doc/rust/COPYRIGHT-library.html"
            notices.parent.mkdir(parents=True)
            notices.touch()
            (work / "out").mkdir()
            with mock.patch.object(container.os, "confstr", return_value="glibc 2.28", create=True) as glibc, \
                    mock.patch.object(container.subprocess, "run") as run:
                container.compile_all(["pe-stacks", "ue-locres"], container.ROOT, work, container.TARGETS)
                glibc.return_value = "glibc 2.34"
                with self.assertRaisesRegex(SystemExit, "the image has glibc 2.34"):
                    container.compile_all([], container.ROOT, work, container.TARGETS)
        linux, windows = (call.args[0] for call in run.call_args_list)
        self.assertEqual([["pe-stacks" in command, "ue-locres" in command] for command in (linux, windows)], [[True, True], [False, True]])
        for command in (linux, windows):
            self.assertLessEqual({"--offline", "--self-contained", "--max-glibc"}, set(command))

    def test_an_archive_is_unpacked_without_its_installer(self):
        self.assertEqual(self.install(), ["bin/tool", "lib/a/b"])

    def test_an_archive_with_another_hash_is_refused(self):
        with self.assertRaisesRegex(SystemExit, "has the SHA-256 .* and not 0123"):
            self.install("0123")

    def test_a_server_that_does_not_answer_is_said(self):
        with tempfile.TemporaryDirectory() as directory, mock.patch.object(container, "SERVER", Path(directory).as_uri()), \
                self.assertRaisesRegex(SystemExit, "tool-1.tar.xz can't be downloaded"):
            container.install("tool-1", "0123", Path(directory, "rust"))


if __name__ == "__main__":
    unittest.main()
