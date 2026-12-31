"""Tests of what extract of hsp-unpack does to a folder that isn't empty.

The classes that run the tool hold for the version in Rust too. src/hsp-unpack/Cargo.toml doesn't name this module
among the tests of its executable, which has to behave the same first. StepCase and the classes made of it, Rules and
WindowsStates run the code of the version in Python in this process, so they never tell anything about the executable.
"""
import contextlib
import ctypes
import errno
import io
import os
import shutil
import signal
import socket
import stat
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from test_hsp_unpack import TOOL, ToolCase, hsp, program

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
OLD = b"the file that the user had, longer than the new one\n"
NEW = bytes(range(256)) * 16


class ExtractCase(ToolCase):
    """An output folder, and an archive with one file, b.bin, unless a test says otherwise."""

    def setUp(self):
        super().setUp()
        self.base = Path(self.folder.name).resolve()
        self.out = self.base / "out"
        self.out.mkdir()
        self.file = self.out / "b.bin"

    def extract(self, files=(("b.bin", NEW),), target=None):
        path = self.write(program(list(files)))
        return self.run_tool("extract", path, str(target or self.out))

    def assert_no_leftover(self, folder=None):
        self.assertEqual([name for name in os.listdir(folder or self.out) if name.startswith(".hsp-unpack-")], [])

    def assert_refused(self, result, name="b.bin"):
        code, out, err = result
        self.assertEqual(code, 2, out + err)
        self.assertIn(name, err)
        self.assertEqual(out, "")


class SafeExtraction(ExtractCase):
    """What extract does to a folder that isn't empty. These run the tool, on every system."""

    def test_file_that_exists_is_replaced_and_keeps_its_other_names(self):
        self.file.write_bytes(OLD)
        other = self.base / "other"
        os.link(self.file, other)
        code, out, err = self.extract()
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(self.file.read_bytes(), NEW)
        self.assertEqual(other.read_bytes(), OLD)
        self.assert_no_leftover()

    def test_new_folder_gets_every_file_and_nothing_else(self):
        target = self.base / "new" / "folder"
        files = [("a", b""), ("b.bin", NEW), ("con", b"x")]
        self.assertEqual(self.extract(files, target)[0], 0)
        self.assertEqual({name: (target / name).read_bytes() for name in os.listdir(target)},
                         {"a": b"", "b.bin": NEW, "_con": b"x"})

    def test_input_is_never_written_over(self):
        # By its own name.
        path = self.write(program([("first", b"1"), ("keygen.exe", NEW)]))
        data = Path(path).read_bytes()
        code, _, err = self.run_tool("extract", path, self.folder.name)
        self.assertEqual(code, 2)
        self.assertIn("keygen.exe", err)
        self.assertEqual(Path(path).read_bytes(), data)
        self.assertEqual((self.base / "first").read_bytes(), b"1")
        self.assert_no_leftover(self.base)
        # By a hard link to it.
        path = self.write(program([("b.bin", NEW)]))
        data = Path(path).read_bytes()
        os.link(path, self.file)
        self.assert_refused(self.run_tool("extract", path, str(self.out)))
        self.assertEqual(Path(path).read_bytes(), data)
        self.assert_no_leftover()

    def test_folder_with_the_name_of_a_file_is_refused(self):
        self.file.mkdir()
        (self.file / "keep").write_bytes(OLD)
        self.assert_refused(self.extract())
        self.assertEqual((self.file / "keep").read_bytes(), OLD)
        self.assert_no_leftover()

    def test_read_only_file_is_refused_and_the_files_before_it_stay(self):
        self.file.write_bytes(OLD)
        os.chmod(self.file, stat.S_IREAD)
        self.addCleanup(os.chmod, self.file, stat.S_IREAD | stat.S_IWRITE)
        code, _, err = self.extract([("a", b"first"), ("b.bin", NEW), ("c", b"last")])
        # root writes over a file without permission to.
        if os.name == "nt" or os.geteuid():
            self.assertEqual(code, 2)
            self.assertIn("b.bin", err)
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assertEqual(sorted(os.listdir(self.out)), ["a", "b.bin"])
        self.assert_no_leftover()

    def test_program_that_is_running_is_refused(self):
        if os.name == "nt":
            source, name, args = Path(os.environ["SystemRoot"], "System32", "PING.EXE"), "ping.exe", ["-n", "60", "127.0.0.1"]
        else:
            source, name, args = Path(shutil.which("sleep")).resolve(), "sleep", ["60"]
        running = self.out / name
        shutil.copyfile(source, running)
        os.chmod(running, 0o755)
        data = running.read_bytes()
        process = subprocess.Popen([str(running), *args], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.addCleanup(process.wait)
        self.addCleanup(process.kill)
        self.assert_refused(self.extract([(name, NEW)]), name)
        self.assertIsNone(process.poll(), "the program that was to be running ended on its own")
        self.assertEqual(running.read_bytes(), data)
        self.assert_no_leftover()


class StepCase(ExtractCase):
    """The Python code run in this process, to change something between two of its steps. They don't run the executable."""

    def inside(self, files=(("b.bin", NEW),), target=None):
        path = self.write(program(list(files)))
        out, err = io.StringIO(), io.StringIO()
        argv = ["hsp-unpack", "extract", path, str(target or self.out)]
        with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = hsp.main()
        return code, out.getvalue(), err.getvalue()

    def before(self, owner, name, action):
        """Run action once, right before the first call of a function."""
        real, done = getattr(owner, name), []

        def call(*args, **kwargs):
            if not done:
                done.append(True)
                action()
            return real(*args, **kwargs)

        return mock.patch.object(owner, name, call)



HAS_UNNAMED_FILES = hasattr(os, "O_TMPFILE") and hsp.is_recent(os.uname().release)


def without_unnamed_files():
    """Act as a system without O_TMPFILE, where a new file is written under a temporary name."""
    if not hasattr(os, "O_TMPFILE"):
        return contextlib.nullcontext()
    real = os.open

    def refusing(path, flags, *args, **kwargs):
        if flags & os.O_TMPFILE == os.O_TMPFILE:
            raise OSError(errno.EOPNOTSUPP, os.strerror(errno.EOPNOTSUPP))
        return real(path, flags, *args, **kwargs)

    return mock.patch.object(hsp.os, "open", refusing)


class Rules(unittest.TestCase):
    """What the code decides from the state of a file and of its folder, with values, so it runs everywhere."""

    def test_file_that_someone_else_can_have_put_in_a_sticky_folder(self):
        root, someone = 0, 1000
        for mode, folder_owner, file_owner, user, planted in (
            (0o41777, root, someone, root, True),
            (0o41775, root, someone, root, True),
            (0o41757, root, someone, root, True),
            (0o41777, root, root, someone, False),  # of the owner of the folder
            (0o41777, root, someone, someone, False),  # of the user
            (0o41755, root, someone, root, False),  # nobody else can put a file there
            (0o40777, root, someone, root, False),  # not sticky
        ):
            with self.subTest(mode=oct(mode), folder=folder_owner, file=file_owner, user=user):
                folder = SimpleNamespace(st_mode=mode, st_uid=folder_owner)
                self.assertIs(hsp.is_planted(folder, SimpleNamespace(st_uid=file_owner), user), planted)

    def test_files_without_a_name_need_linux_6(self):
        for release, recent in (("6.0.0", True), ("7.3.8-arch1-1", True), ("10.1", True), ("5.19.17", False),
                                ("5.15.167.4-microsoft-standard-WSL2", False), ("4.18.0-553.el8.x86_64", False),
                                ("", False), ("unknown", False)):
            with self.subTest(release):
                self.assertIs(hsp.is_recent(release), recent)

    def test_every_change_of_a_file_is_seen(self):
        before = dict.fromkeys(("st_dev", "st_ino", "st_mode", "st_uid", "st_gid", "st_size", "st_mtime_ns", "st_ctime_ns",
                                "st_atime_ns"), 1)
        self.assertFalse(hsp.is_changed(SimpleNamespace(**before), SimpleNamespace(**before)))
        for field in before:
            with self.subTest(field):
                now = SimpleNamespace(**dict(before, **{field: 2}))
                # Reading the file changes the time of access, and that is no change of it.
                self.assertEqual(hsp.is_changed(SimpleNamespace(**before), now), field != "st_atime_ns")


class ExtractionSteps(StepCase):
    def test_interruption_in_the_middle_of_a_file_keeps_the_old_one(self):
        self.file.write_bytes(OLD)
        real = os.write

        def interrupted(descriptor, data):
            real(descriptor, bytes(data[:100]))
            signal.raise_signal(signal.SIGINT)
            raise AssertionError("SIGINT didn't raise KeyboardInterrupt")

        with mock.patch.object(hsp.os, "write", interrupted), self.assertRaises(KeyboardInterrupt):
            self.inside()
        self.assertEqual(self.file.read_bytes(), OLD)
        self.assert_no_leftover()

    def test_failure_in_the_middle_of_a_file_keeps_the_old_one(self):
        real = os.write
        for number in (errno.ENOSPC, errno.EIO):
            with self.subTest(errno.errorcode[number]):
                self.file.write_bytes(OLD)

                def failing(descriptor, data):
                    if len(data) < len(NEW):
                        return real(descriptor, data)
                    real(descriptor, bytes(data[:100]))
                    raise OSError(number, os.strerror(number))

                with mock.patch.object(hsp.os, "write", failing):
                    result = self.inside([("a", b"first"), ("b.bin", NEW)])
                self.assert_refused(result)
                self.assertEqual(self.file.read_bytes(), OLD)
                self.assertEqual((self.out / "a").read_bytes(), b"first")
                self.assert_no_leftover()

    def test_temporary_name_that_is_taken_is_left_alone(self):
        taken = self.out / f".hsp-unpack-{os.getpid()}-0.part"
        taken.write_bytes(OLD)
        self.file.write_bytes(OLD)
        self.assertEqual(self.inside()[0], 0)
        self.assertEqual(taken.read_bytes(), OLD)
        self.assertEqual(self.file.read_bytes(), NEW)
        self.assertEqual(sorted(os.listdir(self.out)), sorted([taken.name, "b.bin"]))

    def test_no_free_temporary_name_is_an_error(self):
        names = [f".hsp-unpack-{os.getpid()}-{number}.part" for number in range(hsp.TEMPORARY_TRIES)]
        for name in names:
            (self.out / name).write_bytes(OLD)
        self.file.write_bytes(OLD)
        self.assert_refused(self.inside())
        self.assertEqual(self.file.read_bytes(), OLD)
        self.assertEqual(sorted(os.listdir(self.out)), sorted([*names, "b.bin"]))


class WindowsStates(ExtractCase):
    """The decisions of the Windows code about what it finds, with the calls of Windows replaced, so they run everywhere."""

    def settle(self, done, path=None, backup=None, has_links=True, move=True):
        """Lay out a destination and a backup, each None, "old", "empty" or some bytes, and settle them."""
        folder = hsp.WindowsOutputFolder.__new__(hsp.WindowsOutputFolder)
        folder.has_links = has_links

        def state(found):
            try:
                return os.lstat(found)
            except FileNotFoundError:
                return None

        def move_file(source, target, flags):
            if move:
                os.rename(source, target)
            return move

        def delete_file(found):
            os.unlink(found)
            return True

        folder._state = state
        folder.api = SimpleNamespace(MoveFileExW=move_file, DeleteFileW=delete_file)
        original = self.base / "original"
        original.write_bytes(OLD)
        old = os.stat(original)
        names = {"path": self.out / "b.bin", "backup": self.out / "backup"}
        for found in names.values():
            if found.exists():
                found.unlink()
        for name, content in (("path", path), ("backup", backup)):
            if content == "old":
                os.rename(original, names[name])
            elif content is not None:
                names[name].write_bytes(b"" if content == "empty" else content)
        placeholder = os.stat(names["backup"]) if backup == "empty" else old
        message = folder._settle(str(names["path"]), "b.bin", str(names["backup"]), placeholder, old, done)
        return message, {name: found.read_bytes() for name, found in names.items() if found.exists()}

    def test_old_file_that_only_the_backup_has_is_put_back(self):
        # ERROR_UNABLE_TO_MOVE_REPLACEMENT_2 leaves it there.
        self.assertEqual(self.settle(False, backup="old"), (None, {"path": OLD}))

    def test_old_file_that_cannot_be_put_back_is_told_and_kept(self):
        message, files = self.settle(False, backup="old", move=False)
        self.assertIn("is at", message)
        self.assertEqual(files, {"backup": OLD})

    def test_unused_backup_name_is_removed(self):
        self.assertEqual(self.settle(False, path="old", backup="empty"), (None, {"path": OLD}))

    def test_backup_of_a_replaced_file_is_removed(self):
        for has_links in (True, False):
            with self.subTest(has_links=has_links):
                self.assertEqual(self.settle(True, path=NEW, backup="old", has_links=has_links), (None, {"path": NEW}))

    def test_backup_that_is_not_the_old_file_is_never_removed(self):
        # What a link put at the destination would leave, and another file written there meanwhile.
        for done, path, backup in ((True, NEW, b"someone else's"), (False, NEW, "old")):
            with self.subTest(done=done):
                message, files = self.settle(done, path=path, backup=backup)
                self.assertIn("was left", message)
                self.assertEqual(files, {"path": NEW, "backup": OLD if backup == "old" else backup})

    def test_reparse_points_that_stand_for_something_else_are_refused(self):
        folder = hsp.WindowsOutputFolder.__new__(hsp.WindowsOutputFolder)
        for attributes, tag, what in (
            (0x400, 0xA000000C, "a symbolic link"), (0x410, 0xA0000003, "a junction"), (0x400, 0xA000001D, "a symbolic link"),
            (0x400, 0x80000023, "a socket"), (0x400, 0x8000001B, "an app execution alias"), (0x400, 0x80000024, "a pipe"),
            (0x400, 0xA0000019, "a reparse point that leads elsewhere"), (0x10, 0, "a folder"),
            # A file of OneDrive, a deduplicated one, a compressed one and a plain one.
            (0x400, 0x9000001A, None), (0x400, 0x9000601A, None), (0x400, 0x80000013, None), (0x400, 0x80000017, None),
            (0x20, 0, None),
        ):
            with self.subTest(attributes=hex(attributes), tag=hex(tag)):
                folder._attributes = lambda descriptor, shown: (attributes, tag)
                if what is None:
                    folder._require_file(0, "b.bin")
                    continue
                with self.assertRaisesRegex(hsp.HspError, f"b.bin: {what} is there"):
                    folder._require_file(0, "b.bin")


if os.name != "nt":
    class UnixExtraction(ExtractCase):
        """Links, special files and metadata of Unix. These run the tool."""

        def outside(self):
            path = self.base / "outside"
            path.write_bytes(OLD)
            return path

        def test_link_is_never_written_through(self):
            target = self.outside()
            inward = self.out / "inward"
            inward.write_bytes(OLD)
            loop = self.out / "loop"
            loop.symlink_to("b.bin")
            for name, link in (("out", target), ("dangling", self.base / "missing"), ("inward", inward), ("loop", loop)):
                with self.subTest(name):
                    self.file.symlink_to(link)
                    self.assert_refused(self.extract())
                    self.assertEqual(os.readlink(self.file), str(link))
                    self.assertEqual(target.read_bytes(), OLD)
                    self.assertEqual(inward.read_bytes(), OLD)
                    self.assertFalse((self.base / "missing").exists())
                    self.assert_no_leftover()
                    self.file.unlink()

        def test_pipe_and_socket_are_refused_without_waiting(self):
            os.mkfifo(self.file)
            self.assert_refused(self.extract())
            self.assertTrue(stat.S_ISFIFO(os.lstat(self.file).st_mode))
            self.file.unlink()
            with socket.socket(socket.AF_UNIX) as server:
                here = os.getcwd()
                os.chdir(self.out)
                try:
                    server.bind("b.bin")  # a short path, since the one of a socket has a small limit
                finally:
                    os.chdir(here)
                self.assert_refused(self.extract())
                self.assertTrue(stat.S_ISSOCK(os.lstat(self.file).st_mode))
            self.assert_no_leftover()

        def test_own_file_in_a_sticky_folder_that_others_write_is_replaced(self):
            os.chmod(self.out, 0o1777)
            self.file.write_bytes(OLD)
            self.assertEqual(self.extract()[0], 0)
            self.assertEqual(self.file.read_bytes(), NEW)

        if sys.platform == "linux":
            def test_file_with_a_lease_is_replaced_once_it_is_given_up(self):
                self.file.write_bytes(OLD)
                # A read lease, which opening to write breaks, as a file server has on a file that a client reads.
                code = ("import fcntl, os, signal, sys\n"
                        "signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGIO])\n"
                        "file = os.open(sys.argv[1], os.O_RDONLY)\n"
                        "fcntl.fcntl(file, fcntl.F_SETLEASE, fcntl.F_RDLCK)\n"
                        "print('leased', flush=True)\n"
                        "signal.sigwait([signal.SIGIO])\n"
                        "fcntl.fcntl(file, fcntl.F_SETLEASE, fcntl.F_UNLCK)\n"
                        "print('given up', flush=True)\n")
                holder = subprocess.Popen([sys.executable, "-c", code, str(self.file)], stdout=subprocess.PIPE, text=True)
                self.addCleanup(holder.wait)
                self.addCleanup(holder.stdout.close)
                self.addCleanup(holder.kill)
                self.assertEqual(holder.stdout.readline(), "leased\n")
                status, _, err = self.extract()
                self.assertEqual((status, err), (0, ""))
                self.assertEqual(holder.stdout.readline(), "given up\n")
                self.assertEqual(self.file.read_bytes(), NEW)
                self.assert_no_leftover()

        def test_folder_given_through_a_link_is_followed(self):
            link = self.base / "link"
            link.symlink_to(self.out)
            self.file.write_bytes(OLD)
            self.assertEqual(self.extract(target=link)[0], 0)
            self.assertEqual(self.file.read_bytes(), NEW)
            self.assertTrue(link.is_symlink())

        def test_replacement_keeps_the_permissions_but_not_setuid(self):
            for mode, kept in ((0o600, 0o600), (0o644, 0o644), (0o775, 0o775), (0o4755, 0o755), (0o2750, 0o750), (0o200, 0o200)):
                with self.subTest(oct(mode)):
                    self.file.unlink(missing_ok=True)
                    self.file.write_bytes(OLD)
                    os.chmod(self.file, mode)
                    self.assertEqual(self.extract()[0], 0)
                    self.assertEqual(oct(stat.S_IMODE(os.stat(self.file).st_mode)), oct(kept))
                    os.chmod(self.file, 0o600)
                    self.assertEqual(self.file.read_bytes(), NEW)

        def test_new_file_gets_what_the_umask_leaves(self):
            path = self.write(program([("b.bin", NEW)]))
            subprocess.run([sys.executable, TOOL, "extract", path, str(self.out)], check=True, capture_output=True,
                           preexec_fn=lambda: os.umask(0o027), timeout=60)
            self.assertEqual(oct(stat.S_IMODE(os.stat(self.file).st_mode)), oct(0o640))

        def test_file_of_the_user_that_the_user_cannot_write_is_refused(self):
            self.file.write_bytes(OLD)
            os.chmod(self.file, 0o464)
            code = self.extract()[0]
            if os.geteuid():  # root can
                self.assertEqual(code, 2)
                self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_folder_without_write_permission_keeps_the_file(self):
            self.file.write_bytes(OLD)
            os.chmod(self.out, 0o555)
            self.addCleanup(os.chmod, self.out, 0o755)
            result = self.extract()
            if os.geteuid():
                self.assert_refused(result)
                self.assertEqual(self.file.read_bytes(), OLD)
                self.assertEqual(os.listdir(self.out), ["b.bin"])

        def test_folder_that_cannot_be_listed_is_written(self):
            self.file.write_bytes(OLD)
            os.chmod(self.out, 0o300)
            self.addCleanup(os.chmod, self.out, 0o755)
            self.assertEqual(self.extract([("b.bin", NEW), ("c", b"new")])[0], 0)
            os.chmod(self.out, 0o755)
            self.assertEqual((self.file.read_bytes(), (self.out / "c").read_bytes()), (NEW, b"new"))

        def test_full_disk_in_the_middle_of_a_file_keeps_the_old_one(self):
            self.file.write_bytes(OLD)
            path = self.write(program([("a", b"first"), ("b.bin", bytes(1 << 20))]))
            # A file over the limit of the shell fails as on a full disk, once its signal is ignored.
            done = subprocess.run(["sh", "-c", 'trap "" XFSZ; ulimit -f 64; exec "$@"', "sh", sys.executable, TOOL, "extract",
                                   path, str(self.out)], capture_output=True, timeout=60)
            self.assertEqual(done.returncode, 2, done.stderr)
            self.assertIn(b"b.bin", done.stderr)
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assertEqual(sorted(os.listdir(self.out)), ["a", "b.bin"])


if hasattr(os, "listxattr"):
    def acl(*entries):
        """A POSIX ACL as the attribute that holds it, from triples of tag, permissions and user or group."""
        return struct.pack("<I", 2) + b"".join(struct.pack("<HHI", *entry) for entry in entries)


    # user::rw-, user:NAME:rw-, group::r--, mask::rw-, other::---. The name is the one of the user, which every user
    # namespace has.
    NAMED_ACL = acl((1, 6, 0xFFFFFFFF), (2, 6, os.getuid()), (4, 4, 0xFFFFFFFF), (16, 6, 0xFFFFFFFF), (32, 0, 0xFFFFFFFF))


    class UnixAttributes(ExtractCase):
        """The owner, group, extended attributes and ACL of a replaced file, on Linux."""

        def test_extended_attributes_and_acl_are_kept(self):
            self.file.write_bytes(OLD)
            os.setxattr(self.file, "user.comment", b"mine")
            os.setxattr(self.file, "system.posix_acl_access", NAMED_ACL)
            self.assertEqual(self.extract()[0], 0)
            self.assertEqual(self.file.read_bytes(), NEW)
            self.assertEqual(os.getxattr(self.file, "user.comment"), b"mine")
            self.assertEqual(os.getxattr(self.file, "system.posix_acl_access"), NAMED_ACL)

        def test_acl_of_the_folder_is_not_added_to_a_replaced_file(self):
            self.file.write_bytes(OLD)
            os.chmod(self.file, 0o640)
            os.setxattr(self.out, "system.posix_acl_default", NAMED_ACL)
            self.assertEqual(self.extract([("b.bin", NEW), ("c", b"new")])[0], 0)
            self.assertNotIn("system.posix_acl_access", os.listxattr(self.file))
            self.assertEqual(oct(stat.S_IMODE(os.stat(self.file).st_mode)), oct(0o640))
            # A new file gets it, as before.
            self.assertIn("system.posix_acl_access", os.listxattr(self.out / "c"))

        def test_new_file_gets_what_writing_it_under_its_name_would_give(self):
            os.setxattr(self.out, "system.posix_acl_default", NAMED_ACL)
            own = os.stat(self.out).st_gid
            os.chown(self.out, -1, next((group for group in os.getgroups() if group not in (own, 65534)), own))
            os.chmod(self.out, 0o2775)
            written = self.out / "written"
            written.write_bytes(b"")
            self.assertEqual(self.extract()[0], 0)
            for read in (lambda path: oct(os.stat(path).st_mode), lambda path: os.stat(path).st_gid,
                         lambda path: os.getxattr(path, "system.posix_acl_access")):
                self.assertEqual(read(self.file), read(written))

        def test_group_is_kept(self):
            self.file.write_bytes(OLD)
            own = os.stat(self.file).st_gid
            # A group that a user namespace doesn't map shows as 65534, and no file can be given to it.
            group = next((group for group in os.getgroups() if group not in (own, 65534)), own)
            os.chown(self.file, -1, group)
            self.assertEqual(self.extract()[0], 0)
            self.assertEqual(os.stat(self.file).st_gid, group)
            self.assertEqual(self.file.read_bytes(), NEW)


    class UnixSteps(StepCase):
        """Changes made between two steps of the Python code on Unix. They don't run the executable."""

        def assert_old_stays(self, result, content=OLD):
            self.assert_refused(result)
            self.assertEqual(self.file.read_bytes(), content)
            self.assert_no_leftover()

        def test_folder_swapped_for_a_link_does_not_take_the_files_elsewhere(self):
            for swapped in ("write", "rename"):
                for above in (False, True):
                    with self.subTest(before=swapped, folder_above=above):
                        base = Path(tempfile.mkdtemp(dir=self.base))
                        out = base / "parent" / "out"
                        out.mkdir(parents=True)
                        (out / "b.bin").write_bytes(OLD)
                        evil = base / "evil"
                        (evil / "out").mkdir(parents=True)
                        (evil / "out" / "b.bin").write_bytes(OLD)
                        folder = out.parent if above else out
                        moved = base / "moved"

                        def swap():
                            os.rename(folder, moved)  # not os.replace, which the tool may be in
                            folder.symlink_to(evil if above else evil / "out")

                        real_rename = os.rename

                        def swapping_rename(*args, **kwargs):
                            if not moved.exists():
                                real_rename(folder, moved)
                                folder.symlink_to(evil if above else evil / "out")
                            return real_rename(*args, **kwargs)

                        patch = self.before(hsp.os, "write", swap) if swapped == "write" else \
                            mock.patch.object(hsp.os, "rename", swapping_rename)
                        with patch:
                            code, _, err = self.inside([("b.bin", NEW), ("c", b"new")], out)
                        self.assertEqual(code, 2, err)
                        self.assertIn("moved or replaced", err)
                        real = moved / "out" if above else moved
                        self.assertEqual((real / "b.bin").read_bytes(), NEW)
                        self.assertEqual((real / "c").read_bytes(), b"new")
                        self.assertEqual(os.listdir(evil / "out"), ["b.bin"])
                        self.assertEqual((evil / "out" / "b.bin").read_bytes(), OLD)

        def test_link_to_the_folder_that_is_changed_ends_with_2(self):
            link, other = self.base / "link", self.base / "other"
            other.mkdir()
            link.symlink_to(self.out)

            def retarget():
                link.unlink()
                link.symlink_to(other)

            with self.before(hsp.os, "write", retarget):
                code, out, err = self.inside(target=link)
            self.assertEqual((code, out), (2, ""), err)
            self.assertIn("moved or replaced", err)
            self.assertEqual(self.file.read_bytes(), NEW)
            self.assertEqual(os.listdir(other), [])

        def test_old_file_that_changes_while_the_new_one_is_written_is_not_replaced(self):
            def append():
                with open(self.file, "ab") as output:
                    output.write(b"more")

            for what, change, content, mode in (("permissions", lambda: os.chmod(self.file, 0o600), OLD, 0o600),
                                                ("content", append, OLD + b"more", 0o644)):
                with self.subTest(what):
                    self.file.write_bytes(OLD)
                    os.chmod(self.file, 0o644)
                    with self.before(hsp.os, "write", change):
                        result = self.inside()
                    self.assertIn("the output changed", result[2])
                    self.assert_old_stays(result, content)
                    self.assertEqual(oct(stat.S_IMODE(os.stat(self.file).st_mode)), oct(mode))

        def test_file_that_someone_else_put_in_a_shared_sticky_folder_is_refused(self):
            os.chmod(self.out, 0o1777)
            self.file.write_bytes(OLD)
            folder, real, user = os.stat(self.out), os.fstat, os.geteuid()

            def of_another_owner(descriptor):
                found = real(descriptor)
                if not os.path.samestat(found, folder):
                    return found
                values = list(found)
                values[stat.ST_UID] += 1
                return os.stat_result(values)

            # The file is of neither who extracts nor the owner of the folder.
            with mock.patch.object(hsp.os, "fstat", of_another_owner), \
                    mock.patch.object(hsp.os, "geteuid", return_value=user + 2):
                result = self.inside()
            self.assertIn("sticky folder", result[2])
            self.assert_old_stays(result)

        def test_what_else_the_folder_gives_a_new_file_stays(self):
            self.file.write_bytes(OLD)
            real = os.open

            def with_an_attribute(path, flags, *args, **kwargs):
                descriptor = real(path, flags, *args, **kwargs)
                if flags & os.O_EXCL and str(path).endswith(".part"):
                    os.setxattr(descriptor, "user.given-by-the-folder", b"yes")
                return descriptor

            with mock.patch.object(hsp.os, "open", with_an_attribute):
                self.assertEqual(self.inside()[0], 0)
            self.assertEqual(os.getxattr(self.file, "user.given-by-the-folder"), b"yes")

        if hasattr(os, "O_PATH"):
            def test_pipe_that_takes_the_place_of_a_leased_file_is_not_waited_for(self):
                self.file.write_bytes(OLD)
                real = os.open

                def leased(path, flags, *args, **kwargs):
                    if path == "b.bin" and flags & os.O_NONBLOCK:
                        self.file.unlink()
                        os.mkfifo(self.file)
                        raise BlockingIOError(errno.EAGAIN, os.strerror(errno.EAGAIN))
                    return real(path, flags, *args, **kwargs)

                with mock.patch.object(hsp.os, "open", leased):
                    result = self.inside()
                self.assert_refused(result)
                self.assertIn("a pipe", result[2])
                self.assert_no_leftover()

        def test_temporary_name_that_cannot_be_removed_ends_with_2(self):
            real = os.unlink

            def refused(path, *args, **kwargs):
                if str(path).startswith(".hsp-unpack-"):
                    raise PermissionError(errno.EPERM, os.strerror(errno.EPERM))
                return real(path, *args, **kwargs)

            with without_unnamed_files(), mock.patch.object(hsp.os, "unlink", refused):
                code, _, err = self.inside()
            self.assertEqual(code, 2, err)
            self.assertIn("was left", err)
            self.assertEqual(self.file.read_bytes(), NEW)

        def test_system_without_unnamed_files_gets_new_files(self):
            with without_unnamed_files():
                self.assertEqual(self.inside()[0], 0)
            self.assertEqual(os.listdir(self.out), ["b.bin"])
            self.assertEqual(self.file.read_bytes(), NEW)

        def test_link_put_at_the_destination_while_it_is_written_is_not_followed(self):
            outside = self.base / "outside"
            outside.write_bytes(OLD)
            self.file.write_bytes(OLD)

            def swap():
                self.file.unlink()
                self.file.symlink_to(outside)

            with self.before(hsp.os, "write", swap):
                result = self.inside()
            self.assert_refused(result)
            self.assertEqual(os.readlink(self.file), str(outside))
            self.assertEqual(outside.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_file_put_at_the_destination_while_it_is_written_is_not_replaced(self):
            other = self.base / "other"
            other.write_bytes(b"newer work")
            self.file.write_bytes(OLD)
            with self.before(hsp.os, "write", lambda: os.rename(other, self.file)):
                self.assert_old_stays(self.inside(), b"newer work")

        def test_what_appears_at_a_new_name_is_not_replaced(self):
            def appear():
                self.file.write_bytes(b"newer work")

            for hard_links in (True, False):
                with self.subTest(hard_links=hard_links):
                    self.file.unlink(missing_ok=True)
                    patches = [self.before(hsp.os, "write", appear)]
                    if not hard_links:
                        patches.append(mock.patch.object(hsp.os, "link", side_effect=PermissionError(errno.EPERM, "no")))
                    with contextlib.ExitStack() as stack:
                        for patch in patches:
                            stack.enter_context(patch)
                        result = self.inside()
                    self.assert_old_stays(result, b"newer work")

        def test_file_system_without_hard_links_gets_new_files(self):
            with mock.patch.object(hsp.os, "link", side_effect=PermissionError(errno.EPERM, "no")):
                self.assertEqual(self.inside()[0], 0)
            self.assertEqual(os.listdir(self.out), ["b.bin"])
            self.assertEqual(self.file.read_bytes(), NEW)

        def test_name_of_a_renamed_temporary_file_is_left_alone(self):
            # Another extraction, from another container or machine, can take the name as soon as it is free.
            self.file.write_bytes(OLD)
            real = os.rename
            taken = []

            def renamed(source, target, **folders):
                real(source, target, **folders)
                taken.append(self.out / source)
                taken[0].write_bytes(b"of another one")

            with mock.patch.object(hsp.os, "rename", renamed):
                self.assertEqual(self.inside()[0], 0)
            self.assertEqual(taken[0].read_bytes(), b"of another one")

        def test_refused_rename_keeps_the_old_file(self):
            self.file.write_bytes(OLD)
            with mock.patch.object(hsp.os, "rename", side_effect=OSError(errno.EIO, os.strerror(errno.EIO))):
                self.assert_old_stays(self.inside())

        def test_new_content_is_closed_to_others_while_it_is_written(self):
            self.file.write_bytes(OLD)
            os.chmod(self.file, 0o644)
            modes = []
            real = os.write

            def looking(descriptor, data):
                modes.append(stat.S_IMODE(os.fstat(descriptor).st_mode))
                return real(descriptor, data)

            with mock.patch.object(hsp.os, "write", looking):
                self.assertEqual(self.inside()[0], 0)
            self.assertEqual(modes[0] & 0o177, 0, oct(modes[0]))

        def test_metadata_that_cannot_be_kept_refuses_the_replacement(self):
            refused = PermissionError(errno.EPERM, os.strerror(errno.EPERM))
            open_old = hsp.OutputFolder._open_old

            def of_another_user(folder, name, path):
                old, info = open_old(folder, name, path)
                values = list(info)
                values[stat.ST_UID] += 1
                return old, os.stat_result(values)

            def odd_mode(folder, name, path):
                old, info = open_old(folder, name, path)
                values = list(info)
                values[stat.ST_MODE] ^= 0o010
                return old, os.stat_result(values)

            for what, patches in (
                ("owner", [mock.patch.object(hsp.OutputFolder, "_open_old", of_another_user),
                           mock.patch.object(hsp.os, "fchown", side_effect=refused)]),
                ("user.comment", [mock.patch.object(hsp.os, "setxattr", side_effect=refused)]),
                ("user.comment", [mock.patch.object(hsp.os, "getxattr", side_effect=refused)]),
                ("extended attributes", [mock.patch.object(hsp.os, "listxattr", side_effect=refused)]),
                ("permissions", [mock.patch.object(hsp.OutputFolder, "_open_old", odd_mode),
                                 mock.patch.object(hsp.os, "fchmod", side_effect=refused)]),
            ):
                with self.subTest(what):
                    self.file.write_bytes(OLD)
                    os.setxattr(self.file, "user.comment", b"mine")
                    with contextlib.ExitStack() as stack:
                        for patch in patches:
                            stack.enter_context(patch)
                        result = self.inside()
                    self.assertIn(what, result[2])
                    self.assert_old_stays(result)

        def test_security_attributes_are_not_copied(self):
            names = ["security.capability", "security.selinux", "user.a", "system.posix_acl_access"]
            with mock.patch.object(hsp.os, "listxattr", return_value=names):
                self.assertEqual(hsp.extended_attributes(0), {"user.a", "system.posix_acl_access"})
            with mock.patch.object(hsp.os, "listxattr", side_effect=OSError(errno.ENOTSUP, "no attributes")):
                self.assertEqual(hsp.extended_attributes(0), set())

        def test_signal_that_kills_leaves_the_old_file_and_the_temporary_one(self):
            code = ("import importlib.machinery, os, signal, sys\n"
                    "hsp = importlib.machinery.SourceFileLoader('hsp', sys.argv[1]).load_module()\n"
                    "number, write = int(sys.argv[2]), os.write\n"
                    "def killed(descriptor, data):\n"
                    "    write(descriptor, bytes(data[:100]))\n"
                    "    os.kill(os.getpid(), number)\n"
                    "    signal.pause()\n"
                    "os.write = killed\n"
                    "sys.argv[1:] = ['extract', *sys.argv[3:]]\n"
                    "sys.exit(hsp.main())\n")
            for number, is_new in ((signal.SIGTERM, False), (signal.SIGHUP, False), (signal.SIGKILL, False),
                                   (signal.SIGTERM, True), (signal.SIGKILL, True)):
                if is_new and not HAS_UNNAMED_FILES:
                    continue
                with self.subTest(number.name, is_new=is_new):
                    out = Path(tempfile.mkdtemp(dir=self.base))
                    if not is_new:
                        (out / "b.bin").write_bytes(OLD)
                    path = self.write(program([("b.bin", NEW)]))
                    done = subprocess.run([sys.executable, "-c", code, TOOL, str(int(number)), path, str(out)],
                                          capture_output=True, timeout=60,
                                          preexec_fn=lambda: signal.signal(signal.SIGHUP, signal.SIG_DFL))
                    self.assertEqual(done.returncode, -number, done.stderr)
                    if is_new:
                        self.assertEqual(os.listdir(out), [])
                        continue
                    self.assertEqual((out / "b.bin").read_bytes(), OLD)
                    left = [name for name in os.listdir(out) if name != "b.bin"]
                    self.assertEqual(len(left), 1)
                    self.assertRegex(left[0], r"^\.hsp-unpack-\d+-0\.part$")


if HAS_UNNAMED_FILES:
    class UnnamedFileSteps(StepCase):
        """New files without a name, on Linux. They don't run the executable."""

        def test_old_linux_writes_a_new_file_under_a_temporary_name(self):
            seen = []
            old = os.uname_result(("Linux", "host", "5.15.0", "#1", "x86_64"))
            with mock.patch.object(hsp.os, "uname", return_value=old), \
                    self.before(hsp.os, "write", lambda: seen.extend(os.listdir(self.out))):
                self.assertEqual(self.inside()[0], 0)
            self.assertEqual(seen, [f".hsp-unpack-{os.getpid()}-0.part"])
            self.assertEqual(os.listdir(self.out), ["b.bin"])

        def test_new_file_has_no_name_while_it_is_written(self):
            seen = []
            with self.before(hsp.os, "write", lambda: seen.extend(os.listdir(self.out))):
                self.assertEqual(self.inside()[0], 0)
            self.assertEqual(seen, [])
            self.assertEqual(self.file.read_bytes(), NEW)

        def test_error_that_only_closing_tells_leaves_no_file(self):
            duplicate, close, made = os.dup, os.close, []

            def recorded(descriptor):
                made.append(duplicate(descriptor))
                return made[-1]

            def failing(descriptor):
                close(descriptor)
                if made == [descriptor]:
                    made.append(None)
                    raise OSError(errno.EDQUOT, os.strerror(errno.EDQUOT))

            with mock.patch.object(hsp.os, "dup", recorded), mock.patch.object(hsp.os, "close", failing):
                self.assert_refused(self.inside())
            self.assertEqual(os.listdir(self.out), [])

        def test_without_the_folder_of_the_descriptors_a_temporary_name_is_used(self):
            real = os.link

            def without_proc(source, target, **folders):
                if str(source).startswith("/proc/"):
                    raise FileNotFoundError(errno.ENOENT, os.strerror(errno.ENOENT))
                return real(source, target, **folders)

            with mock.patch.object(hsp.os, "link", without_proc):
                self.assertEqual(self.inside()[0], 0)
            self.assertEqual(os.listdir(self.out), ["b.bin"])
            self.assertEqual(self.file.read_bytes(), NEW)


if os.name == "nt":
    class WindowsExtraction(ExtractCase):
        """Links, permissions and metadata of Windows. These run the tool."""

        def command(self, *args):
            done = subprocess.run(args, capture_output=True, timeout=60)
            self.assertEqual(done.returncode, 0, f"{args} failed: {done.stdout!r} {done.stderr!r}")

        def dacl(self, path):
            """The DACL of a file as SDDL, which icacls writes in UTF-16."""
            saved = self.base / "saved.acl"
            self.command("icacls", str(path), "/save", str(saved))
            return saved.read_bytes().decode("utf-16").splitlines()[1]

        def test_file_symlink_and_junction_are_never_written_through(self):
            target = self.base / "outside"
            target.write_bytes(OLD)
            folder = self.base / "folder"
            folder.mkdir()
            (folder / "keep").write_bytes(OLD)
            for name, link in (("link", target), ("dangling link", self.base / "missing")):
                with self.subTest(name):
                    os.symlink(link, self.file)
                    self.assert_refused(self.extract())
                    self.assertTrue(os.path.islink(self.file))
                    self.assertEqual(target.read_bytes(), OLD)
                    self.assertFalse((self.base / "missing").exists())
                    self.assert_no_leftover()
                    os.unlink(self.file)
            self.command("cmd", "/c", "mklink", "/J", str(self.file), str(folder))
            self.addCleanup(os.rmdir, self.file)
            self.assert_refused(self.extract())
            self.assertEqual(os.listdir(folder), ["keep"])
            self.assert_no_leftover()

        def test_folder_given_through_a_junction_is_followed(self):
            junction = self.base / "junction"
            self.command("cmd", "/c", "mklink", "/J", str(junction), str(self.out))
            self.addCleanup(os.rmdir, junction)
            self.file.write_bytes(OLD)
            self.assertEqual(self.extract([("b.bin", NEW), ("c", b"new")], junction)[0], 0)
            self.assertEqual((self.file.read_bytes(), (self.out / "c").read_bytes()), (NEW, b"new"))
            self.assert_no_leftover()

        def test_file_that_another_program_holds_is_refused(self):
            self.file.write_bytes(OLD)
            # Python shares reading and writing, and not deletion.
            with open(self.file, "rb"):
                self.assert_refused(self.extract())
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def owner(self, path):
            # Get-Acl is in a module, which Windows PowerShell doesn't load with the module path of PowerShell 7.
            script = (f"[System.IO.File]::GetAccessControl('{path}', 'Owner').GetOwner("
                      f"[System.Security.Principal.SecurityIdentifier]).Value")
            done = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-Command", script], capture_output=True,
                                  timeout=60, check=True)
            return done.stdout.decode().strip()

        def test_owner_that_differs_from_the_one_of_a_new_file_is_kept(self):
            self.file.write_bytes(OLD)
            own = subprocess.run(["whoami", "/user", "/fo", "csv", "/nh"], capture_output=True, timeout=60, check=True)
            user = own.stdout.decode(errors="replace").strip().rsplit(",", 1)[1].strip('"')
            # The account and the administrators differ, so one of the two isn't who owns a new file.
            default = self.owner(self.file)
            other = user if default != user else "S-1-5-32-544"
            self.command("icacls", str(self.file), "/setowner", f"*{other}")
            self.assertEqual(self.owner(self.file), other)
            code, _, err = self.extract()
            self.assertEqual(code, 0, err)
            self.assertEqual(self.file.read_bytes(), NEW)
            self.assertEqual(self.owner(self.file), other, f"a new file gets {default}")

        def test_owner_that_only_a_privilege_gives_is_kept_or_refuses(self):
            self.file.write_bytes(OLD)
            system = "S-1-5-18"
            self.command("icacls", str(self.file), "/setowner", f"*{system}")
            code, _, err = self.extract()
            # With the privilege to restore files enabled, the owner can be given. It is never changed in silence.
            self.assertEqual(self.owner(self.file), system, f"status {code}: {err}")
            if code:
                self.assertEqual(code, 2, err)
                self.assertIn("owner", err)
                self.assertEqual(self.file.read_bytes(), OLD)
            else:
                self.assertEqual(self.file.read_bytes(), NEW)
            self.assert_no_leftover()

        def test_acl_is_the_same_whether_it_comes_from_the_folder_or_not(self):
            # A file that was only created has the entries of the folder without the mark that icacls leaves.
            for name, change in (("created", None), ("granted", ("/grant", "*S-1-1-0:(R)")),
                                 ("only its own", ("/inheritance:d",)), ("reset", ("/reset",))):
                with self.subTest(name):
                    self.file.unlink(missing_ok=True)
                    self.file.write_bytes(OLD)
                    if change:
                        self.command("icacls", str(self.file), *change)
                    before = self.dacl(self.file)
                    code, _, err = self.extract()
                    self.assertEqual(code, 0, err)
                    self.assertEqual(self.file.read_bytes(), NEW)
                    self.assertEqual(self.dacl(self.file), before)

        def test_replacement_keeps_the_acl_attributes_streams_and_creation_time(self):
            self.file.write_bytes(OLD)
            # Everyone, by the number that every language of Windows has for it.
            self.command("icacls", str(self.file), "/grant", "*S-1-1-0:(R)")
            stream = f"{self.file}:Zone.Identifier"
            with open(stream, "wb") as output:
                output.write(b"[ZoneTransfer]\r\nZoneId=3\r\n")
            self.command("attrib", "+H", "+S", str(self.file))
            before, acl_before = os.stat(self.file), self.dacl(self.file)
            code, _, err = self.extract()
            self.assertEqual(code, 0, err)
            after = os.stat(self.file)
            self.assertEqual(self.file.read_bytes(), NEW)
            self.assertEqual(self.dacl(self.file), acl_before)
            with open(stream, "rb") as source:
                self.assertEqual(source.read(), b"[ZoneTransfer]\r\nZoneId=3\r\n")
            hidden_and_system = stat.FILE_ATTRIBUTE_HIDDEN | stat.FILE_ATTRIBUTE_SYSTEM
            self.assertEqual(after.st_file_attributes & hidden_and_system, hidden_and_system)
            # Before Python 3.12, st_ctime is the creation time on Windows.
            created = "st_birthtime_ns" if hasattr(after, "st_birthtime_ns") else "st_ctime_ns"
            self.assertEqual(getattr(after, created), getattr(before, created))
            self.assert_no_leftover()


    class WindowsSteps(StepCase):
        """Changes made between two steps of the Python code on Windows. They don't run the executable."""

        def calls(self, **replaced):
            """Replace functions of Windows that the tool calls."""
            api = SimpleNamespace(**vars(hsp.windows_api()))
            for name, function in replaced.items():
                setattr(api, name, function)
            return mock.patch.object(hsp, "windows_api", lambda: api)

        def test_folder_and_the_one_above_cannot_be_renamed_while_a_file_is_written(self):
            out = self.base / "parent" / "out"
            out.mkdir(parents=True)
            api = hsp.windows_api()
            renamed, tried = [], []

            def rename_first(*args):
                # When a new file gets its name, no file of the folder is open, so only the held folder is in the way.
                for folder in (out, out.parent):
                    tried.append(folder.name)
                    try:
                        os.rename(folder, f"{folder}-moved")
                    except OSError:
                        continue
                    renamed.append(folder.name)
                    os.rename(f"{folder}-moved", folder)
                return api.MoveFileExW(*args)

            with self.calls(MoveFileExW=rename_first):
                code, _, err = self.inside(target=out)
            self.assertEqual(code, 0, err)
            self.assertEqual(tried, ["out", "parent"])
            self.assertEqual(renamed, [], "the held folder didn't stop these from being renamed")

        def test_temporary_file_that_lands_elsewhere_is_refused(self):
            real = hsp.WindowsOutputFolder._final_path
            seen = []

            def elsewhere(folder, handle):
                seen.append(handle)
                return real(folder, handle) if len(seen) == 1 else "\\\\?\\C:\\elsewhere\\file"

            with mock.patch.object(hsp.WindowsOutputFolder, "_final_path", elsewhere):
                self.assert_refused(self.inside())
            self.assertEqual(os.listdir(self.out), [])

        def test_folder_without_a_final_path_is_refused(self):
            with mock.patch.object(hsp.WindowsOutputFolder, "_final_path", return_value=None):
                code, _, err = self.inside()
            self.assertEqual(code, 2, err)
            self.assertIn("no final path", err)
            self.assertEqual(os.listdir(self.out), [])

        def test_file_that_windows_encrypts_is_refused_before_anything_is_written(self):
            self.file.write_bytes(OLD)
            real = hsp.WindowsOutputFolder._attributes

            def encrypted(folder, descriptor, path):
                attributes, tag = real(folder, descriptor, path)
                return attributes | hsp.ATTRIBUTE_ENCRYPTED, tag

            # Not every Windows encrypts files, so the attribute is given to a common one here.
            with mock.patch.object(hsp.WindowsOutputFolder, "_attributes", encrypted), \
                    mock.patch.object(hsp.WindowsOutputFolder, "_create") as create:
                result = self.inside()
            self.assert_refused(result)
            self.assertIn("a file that Windows encrypts", result[2])
            create.assert_not_called()
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_file_that_cipher_encrypted_is_refused(self):
            self.file.write_bytes(OLD)
            made = subprocess.run(["cipher", "/E", str(self.file)], capture_output=True, timeout=60)
            if not os.stat(self.file).st_file_attributes & stat.FILE_ATTRIBUTE_ENCRYPTED:
                self.skipTest(f"cipher encrypts nothing here: {made.stdout!r}")
            result = self.extract()
            self.assert_refused(result)
            self.assertIn("a file that Windows encrypts", result[2])
            self.assertEqual(self.file.read_bytes(), OLD)

        def test_old_file_that_changes_while_the_new_one_is_written_is_not_replaced(self):
            def append():
                with open(self.file, "ab") as output:
                    output.write(b"more")

            def hide():
                subprocess.run(["attrib", "+H", str(self.file)], check=True, capture_output=True, timeout=60)

            for what, change, content in (("content", append, OLD + b"more"), ("attributes", hide, OLD)):
                with self.subTest(what):
                    self.file.unlink(missing_ok=True)
                    self.file.write_bytes(OLD)
                    with self.before(hsp.os, "write", change):
                        result = self.inside()
                    self.assert_refused(result)
                    self.assertIn("the output changed", result[2])
                    self.assertEqual(self.file.read_bytes(), content)
                    self.assert_no_leftover()

        def test_owner_that_the_new_file_cannot_be_created_with_refuses_the_replacement(self):
            self.file.write_bytes(OLD)
            api = hsp.windows_api()

            def create(path, access, share, security, *rest):
                if security:
                    ctypes.set_last_error(1307)  # ERROR_INVALID_OWNER
                    return hsp.INVALID_HANDLE
                return api.CreateFileW(path, access, share, security, *rest)

            with self.calls(CreateFileW=create):
                result = self.inside()
            self.assert_refused(result)
            self.assertIn("keep the owner", result[2])
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_owner_that_cannot_be_given_refuses_the_replacement(self):
            self.file.write_bytes(OLD)
            # ERROR_INVALID_OWNER, and two owners that are never the same.
            with self.calls(EqualSid=lambda old, new: 0, SetSecurityInfo=lambda *args: 1307):
                result = self.inside()
            self.assert_refused(result)
            self.assertIn("owner", result[2])
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_new_content_is_as_closed_as_the_old_file_while_it_is_written(self):
            subprocess.run(["icacls", str(self.out), "/grant", "*S-1-1-0:(OI)(CI)(R)"], check=True, capture_output=True)
            self.file.write_bytes(OLD)
            subprocess.run(["icacls", str(self.file), "/inheritance:r", "/grant:r", f"{os.environ['USERNAME']}:F"], check=True,
                           capture_output=True)
            listed = []

            def look():
                temporary = next(self.out.glob(".hsp-unpack-*.part"))
                listed.append(subprocess.run(["icacls", str(temporary)], check=True, capture_output=True).stdout)

            with self.before(hsp.os, "write", look):
                code, _, err = self.inside()
            self.assertEqual(code, 0, err)
            self.assertNotIn(b"Everyone:", listed[0])

        def test_every_state_that_a_failed_replacement_leaves_keeps_the_old_file(self):
            api = hsp.windows_api()

            def fails(code, moves_old, interrupted=False):
                def replace(path, temporary, backup, *rest):
                    if moves_old:
                        assert api.MoveFileExW(path, backup, 1)  # MOVEFILE_REPLACE_EXISTING
                    if interrupted:
                        raise KeyboardInterrupt
                    ctypes.set_last_error(code)
                    return 0
                return replace

            # ERROR_UNABLE_TO_REMOVE_REPLACED, ERROR_UNABLE_TO_MOVE_REPLACEMENT and its second kind, and a sharing violation.
            for code, moves_old in ((1175, False), (1176, False), (1177, True), (32, False)):
                with self.subTest(code=code):
                    self.file.write_bytes(OLD)
                    with self.calls(ReplaceFileW=fails(code, moves_old)):
                        self.assert_refused(self.inside())
                    self.assertEqual(self.file.read_bytes(), OLD)
                    self.assert_no_leftover()
            with self.calls(ReplaceFileW=fails(0, True, interrupted=True)), self.assertRaises(KeyboardInterrupt):
                self.inside()
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_link_put_at_the_destination_right_before_the_replacement_is_not_followed(self):
            outside = self.base / "outside"
            outside.write_bytes(OLD)
            self.file.write_bytes(OLD)
            api = hsp.windows_api()

            def replace(*args):
                os.rename(self.file, self.base / "moved")  # a file that is held open can't be removed at once
                os.symlink(outside, self.file)
                return api.ReplaceFileW(*args)

            with self.calls(ReplaceFileW=replace):
                result = self.inside()
            self.assertTrue(outside.exists(), f"ReplaceFileW took the file outside of the folder away: {result}")
            self.assertEqual(outside.read_bytes(), OLD, f"ReplaceFileW followed a link put at the destination: {result}")

        def test_what_appears_at_a_new_name_is_not_replaced(self):
            with self.before(hsp.os, "write", lambda: self.file.write_bytes(b"newer work")):
                result = self.inside()
            self.assert_refused(result)
            self.assertIn("the output changed", result[2])
            self.assertEqual(self.file.read_bytes(), b"newer work")
            self.assert_no_leftover()


if __name__ == "__main__":
    unittest.main()
