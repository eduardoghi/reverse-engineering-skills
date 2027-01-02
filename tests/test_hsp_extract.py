"""Tests of what extract of hsp-unpack does to a folder that isn't empty.

The classes that run the tool hold for the version in Rust too. src/hsp-unpack/Cargo.toml doesn't name this module
among the tests of its executable, which has to behave the same first. StepCase and the classes made of it, Rules and
WindowsRules run the code of the version in Python in this process, so they never tell anything about the executable.
"""
import contextlib
import ctypes
import errno
import functools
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
        result = self.extract()
        self.assert_refused(result)
        self.assertIn("a folder is there", result[2])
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

    def test_mount_is_found_by_its_number(self):
        text = ("22 1 0:27 / / rw,relatime shared:1 - btrfs /dev/sda2 rw,subvol=/@\n"
                "222 22 0:59 / /mnt/a\\040-\\040b rw shared:410 master:2 - cifs //server/share rw,vers=3.1.1\n"
                "31 22 0:60 / /mnt/c rw - 9p C:\\134 rw,aname=drvfs;path=C:\\;uid=0\n"
                "32 22 0:61 / /mnt/d rw - fuse.sshfs  rw\n"
                "33 22 0:62 / /mnt/\f\r\u2028e rw - xfs /dev/sdb1 rw\n"
                "a line of something else\n")
        for number, mount in (("22", ("btrfs", "rw,subvol=/@")), ("2", None), ("59", None), ("a", None),
                              ("222", ("cifs", "rw,vers=3.1.1")),
                              ("31", ("9p", "rw,aname=drvfs;path=C:\\;uid=0")), ("32", ("fuse.sshfs", "rw")),
                              ("33", ("xfs", "rw"))):
            with self.subTest(number):
                self.assertEqual(hsp.mount_of(text, number), mount)

    def test_file_is_only_replaced_on_a_mount_that_is_known_to_show_what_it_has(self):
        no, nothing = OSError(errno.EOPNOTSUPP, "not supported"), OSError(errno.ENODATA, "no data")
        acl, user, nfs4 = "system.posix_acl_access", "user.hsp-unpack", ["system.nfs4_acl"]
        shown = {acl: nothing, user: nothing}
        disks = ("ext2", "ext3", "ext4", "btrfs", "xfs", "f2fs", "bcachefs", "zfs")
        for kind, options, names, answers, told in (
            *((kind, "rw", no, {acl: no, user: no}, True) for kind in ("tmpfs", "ramfs", "overlay", "vfat", "msdos", "exfat")),
            *((kind, "rw,relatime", [], shown, True) for kind in disks),
            *((kind, "rw", [acl], {**shown, acl: b"acl"}, True) for kind in disks),
            # The options of a mount can hide what the disk has.
            *((kind, "rw,noacl", [], {**shown, acl: no}, False) for kind in disks),
            *(("ext4", f"rw,{option},data=ordered", [], shown, False) for option in ("nouser_xattr", "noxattr")),
            ("nfs", "rw,vers=3", [acl], {acl: b"acl", user: no}, False),
            ("nfs", "rw,vers=3", [], {acl: no, user: no}, False),
            ("nfs4", "rw,vers=4.0", nfs4, {acl: no, user: no}, False),
            ("nfs4", "rw,vers=4.2", nfs4, {acl: no, user: nothing}, True),
            ("nfs4", "rw,vers=4.2", ["user.a"], {acl: no, user: nothing}, False),
            # Whatever these answer, and the ones that nobody thought of.
            *((kind, "rw", [acl, "user.a"], shown, False) for kind in (
                "cifs", "smb3", "smbfs", "ntfs", "ntfs3", "fuseblk", "drvfs", "vboxsf", "9p", "virtiofs", "fakeowner", "fuse",
                "fuse.sshfs", "fuse.smbnetfs", "fuse.mergerfs", "ceph", "gpfs", "lustre", "afs", "ecryptfs", "ext", "apfs",
                "a file system of tomorrow", "", "overlayx", "tmpfs2", "ext4x", "xfsx", "nfs4x")),
        ):
            with self.subTest(kind=kind, options=options, answers=answers), \
                    mock.patch.object(hsp.os, "listxattr", create=True, side_effect=[names]), \
                    mock.patch.object(hsp.os, "getxattr", create=True, side_effect=lambda file, name: self.answer(answers[name])):
                self.assertIs(hsp.is_told(hsp.Mount(kind, options), 0), told)
        for kind, told in (("apfs", True), ("hfs", True), ("msdos", False), ("exfat", False), ("smbfs", False), ("nfs", False), ("macfuse", False), ("webdav", False),
                           ("ufsd_NTFS", False), ("virtiofs", False), ("ext4", False), ("", False), ("apfsx", False),
                           ("hfs2", False)):
            with self.subTest(mac=kind):
                self.assertIs(hsp.is_told(hsp.Mount(kind, ""), 0, is_mac=True), told)
        for kind, broken in (("nfs", "list"), ("nfs", acl), ("nfs", user), ("ext4", acl)):
            answers = {**shown, broken: OSError(errno.EIO, "broken")}
            with self.subTest(fails=broken), self.assertRaises(OSError), \
                    mock.patch.object(hsp.os, "listxattr", create=True, side_effect=[answers.get("list", [])]), \
                    mock.patch.object(hsp.os, "getxattr", create=True, side_effect=lambda file, name: self.answer(answers[name])):
                hsp.is_told(hsp.Mount(kind, "rw"), 0)

    def test_file_is_not_replaced_on_a_mac_mount_that_ignores_ownership(self):
        def system(result, flags, kind):
            def fstatfs(folder, found):
                # struct statfs of sys/mount.h has f_flags at byte 64 and f_fstypename at byte 72.
                found[64:68], found[72:88] = flags.to_bytes(4, sys.byteorder), kind.ljust(16, b"\0")
                return result

            return mock.patch("ctypes.CDLL", return_value=SimpleNamespace(fstatfs=fstatfs))

        ignores = 0x00200000  # MNT_IGNORE_OWNERSHIP
        for kind in (b"apfs", b"hfs"):
            for flags, options in ((0, ""), (0xffffffff ^ ignores, ""), (ignores, "noowners"), (0x00a01000, "noowners")):
                with self.subTest(kind=kind, flags=hex(flags)), system(0, flags, kind):
                    mount = hsp.mac_mount(0)
                    self.assertEqual(mount, (kind.decode(), options))
                    self.assertIs(hsp.is_told(mount, 0, is_mac=True), not options)
        with system(-1, 0, b"apfs"):
            self.assertIsNone(hsp.mac_mount(0))

    def answer(self, found):
        if isinstance(found, OSError):
            raise found
        return found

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


SYSTEM_SID = bytes((1, 1, 0, 0, 0, 0, 0, 5, 18, 0, 0, 0))
ADMINISTRATORS_SID = bytes((1, 2, 0, 0, 0, 0, 0, 5, 32, 0, 0, 0, 0x20, 2, 0, 0))
OWNER_RIGHTS_SID = bytes((1, 1, 0, 0, 0, 0, 0, 3, 4, 0, 0, 0))
EVERYONE_SID = bytes((1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0))
LOW_SID = bytes((1, 1, 0, 0, 0, 0, 0, 16, 0, 16, 0, 0))
INHERITED = 0x10
LISTS = 0x4 | 0x10  # SE_DACL_PRESENT and SE_SACL_PRESENT


def ace(kind, flags, rights, sid):
    return struct.pack("<BBHI", kind, flags, 8 + len(sid), rights) + sid


def windows_acl(*entries, revision=2):
    return struct.pack("<BBHHH", revision, 0, 8 + sum(map(len, entries)), len(entries), 0) + b"".join(entries)


def descriptor(control, owner, group, labels=b"", access=b""):
    """A self-relative descriptor in the order that Windows writes it, with the two lists first."""
    at, starts = 20, []
    for part in (labels, access, owner, group):
        starts.append(at if part else 0)
        at += len(part)
    header = struct.pack("<BBHIIII", 1, 0, 0x8000 | control, starts[2], starts[3], starts[0], starts[1])
    return header + labels + access + owner + group


class WindowsRules(unittest.TestCase):
    """What the Windows code decides from the values that Windows gives, so these run everywhere."""

    ENTRIES = (ace(1, 0, 2, EVERYONE_SID), ace(0, INHERITED, 1, EVERYONE_SID))
    LABEL = ace(0x11, INHERITED, 1, LOW_SID)

    def sample(self, control=LISTS):
        """A file with one entry of its own, one from the folder and a label from the folder."""
        return descriptor(control, SYSTEM_SID, EVERYONE_SID, windows_acl(self.LABEL), windows_acl(*self.ENTRIES))

    def test_descriptor_is_read_as_windows_writes_it(self):
        security = hsp.parse_security(self.sample(LISTS | 0x1000 | 0x400))
        self.assertEqual((security.owner, security.group, security.access), (SYSTEM_SID, EVERYONE_SID, self.ENTRIES))
        self.assertEqual((security.protected, security.inherited), (True, True))
        self.assertEqual(security.labels, (ace(0x11, 0, 1, LOW_SID),))
        # What isn't marked as present isn't there, whatever its offset says.
        security = hsp.parse_security(self.sample(0))
        self.assertEqual((security.access, security.labels, security.protected, security.inherited), (None, (), False, False))

    def test_new_file_gets_the_same_access_and_nothing_of_the_folder(self):
        old = hsp.parse_security(self.sample())
        new = hsp.parse_security(hsp.descriptor_to_create(old))
        self.assertEqual((new.owner, new.group), (old.owner, old.group))
        self.assertEqual(new.access, (self.ENTRIES[0], ace(0, 0, 1, EVERYONE_SID)))
        self.assertEqual((new.protected, new.inherited), (True, False))
        # With a SACL the new file wouldn't get the audit entries of the folder.
        self.assertEqual((old.auditable, new.auditable), (True, False))
        plain = hsp.parse_security(descriptor(0x4, SYSTEM_SID, SYSTEM_SID, access=windows_acl(revision=4)))
        written = hsp.descriptor_to_create(plain)
        self.assertEqual(struct.unpack_from("<H", written, 2)[0], 0x9004)
        # The kinds of entry with an object need revision 4, so it stays.
        self.assertEqual(written[struct.unpack_from("<I", written, 16)[0]], 4)

    def test_list_to_create_with_where_changing_it_is_denied_only_adds_that_for_one(self):
        old = hsp.parse_security(self.sample())
        asked = hsp.letting_change_access(old)
        self.assertEqual(asked.access, (ace(0, 0, 0x40000, old.owner), *old.access))
        self.assertEqual(asked._replace(access=old.access), old)

    def test_access_list_is_given_alone_and_as_it_is(self):
        for marks in (0, 0x1000, 0x400, 0x1400):
            with self.subTest(marks=hex(marks)):
                old = hsp.parse_security(self.sample(LISTS | marks))
                written = hsp.descriptor_of_access(old)
                self.assertEqual(hsp.parse_security(written),
                                 old._replace(owner=b"", group=b"", labels=(), auditable=False))
                # Windows drops the mark unless it is asked to keep it.
                self.assertEqual(struct.unpack_from("<H", written, 2)[0] & 0x100 != 0, marks & 0x400 != 0)

    def test_no_access_list_and_an_empty_one_are_told_apart(self):
        none = hsp.parse_security(descriptor(0x4, SYSTEM_SID, SYSTEM_SID))
        empty = hsp.parse_security(descriptor(0x4, SYSTEM_SID, SYSTEM_SID, access=windows_acl()))
        self.assertEqual((none.access, empty.access), (None, ()))
        self.assertFalse(hsp.is_same_security(none, empty))
        for security in (none, empty):
            for written in (hsp.descriptor_to_create(security), hsp.descriptor_of_access(security)):
                self.assertEqual(hsp.parse_security(written).access, security.access)
                # Without this mark, Windows would take the list of the folder.
                self.assertTrue(struct.unpack_from("<H", written, 2)[0] & 0x4)

    def test_every_difference_of_a_descriptor_is_seen(self):
        base = hsp.parse_security(self.sample())
        deny, allow = self.ENTRIES
        for field, value in (
            ("owner", EVERYONE_SID), ("group", SYSTEM_SID), ("access", (allow, deny)), ("access", (deny,)),
            ("access", (deny, ace(0, INHERITED, 3, EVERYONE_SID))), ("access", (deny, ace(0, INHERITED, 1, SYSTEM_SID))),
            ("access", (deny, ace(0, 0, 1, EVERYONE_SID))), ("access", None), ("protected", True), ("inherited", True),
            ("labels", ()), ("auditable", False),
        ):
            with self.subTest(field=field, value=value):
                self.assertFalse(hsp.is_same_security(base, base._replace(**{field: value})))
        self.assertTrue(hsp.is_same_security(base, base._replace(revision=4)))
        self.assertTrue(hsp.is_same_security(None, None))
        self.assertFalse(hsp.is_same_security(base, None))
        self.assertFalse(hsp.is_same_security(None, base))

    def test_list_for_audit_entries_is_seen_also_when_it_looks_empty(self):
        """What Windows gives for each kind of file to who can't read the audit entries."""
        def security(control, labels=b""):
            return hsp.parse_security(descriptor(control, SYSTEM_SID, SYSTEM_SID, labels, windows_acl(*self.ENTRIES)))

        none, null = security(0x4), security(LISTS)  # the second as in a file that had its entries removed
        hidden, labeled = security(LISTS, windows_acl()), security(LISTS, windows_acl(self.LABEL))
        self.assertEqual([one.auditable for one in (none, null, hidden, labeled)], [False, False, True, True])
        self.assertTrue(hsp.is_same_security(none, null))
        self.assertFalse(hsp.is_same_security(none, hidden))
        self.assertIn("has a SACL whose entries Windows doesn't show", str(hsp.may_be_audited("b.bin", hidden)))
        self.assertIn("whether it has audit entries too", str(hsp.may_be_audited("b.bin", labeled)))
        # The folder can have the new file audited when the old one isn't.
        self.assertTrue(hsp.is_same_access(none, hidden) and hsp.is_same_access(hidden, none))
        self.assertFalse(hsp.is_same_access(labeled, hidden) or hsp.is_same_access(hidden, labeled))
        self.assertTrue(hsp.is_same_access(None, None))
        self.assertFalse(hsp.is_same_access(none, None) or hsp.is_same_access(None, none))

    def test_descriptor_that_is_not_whole_is_refused(self):
        whole = self.sample()
        for size in range(len(whole)):
            self.assertIsNone(hsp.parse_security(whole[:size]), f"{size} bytes")
        read = refused = 0
        for at in range(len(whole)):
            for value in range(256):
                found = hsp.parse_security(whole[:at] + bytes((value,)) + whole[at + 1:])
                if found is None:
                    refused += 1
                    continue
                read += 1
                # What is written from it points only inside itself.
                self.assertIsNotNone(hsp.parse_security(hsp.descriptor_to_create(found)), f"{value} at {at}")
        self.assertGreater(min(read, refused), 1000)

    def test_attributes_that_are_missing_are_seen(self):
        for new, old, lacking in (
            (0, 0, None), (0x20, 0x80, None), (0x2022, 0x2022, None), (0x2020, 0x20, None),  # the folder can give more
            (0x20, 0x22, "hidden attribute"), (0x820, 0x820, None), (0x820, 0x20, "compression"),
            (0x20, 0x820, "compression"), (0x4020, 0x20, "encryption"), (0x2, 0x6, "system attribute"),
            (0x6, 0x2006, "not content indexed attribute"),
        ):
            with self.subTest(new=hex(new), old=hex(old)):
                self.assertEqual(hsp.attribute_not_kept(new, old), lacking)

    def test_named_streams_are_read_from_their_list(self):
        def entry(name, size, is_last=False):
            encoded = name.encode("utf-16-le")
            data = struct.pack("<IIqq", 0, len(encoded), size, size) + encoded
            data += bytes(-len(data) % 8)
            return data if is_last else struct.pack("<I", len(data)) + data[4:]

        data = entry("::$DATA", 9) + entry(":Zone.Identifier:$DATA", 26) + entry(":a:$DATA", 0, True)
        self.assertEqual(hsp.parse_streams(data + bytes(64)), [(":Zone.Identifier:$DATA", 26), (":a:$DATA", 0)])
        self.assertEqual(hsp.parse_streams(entry("::$DATA", 9, True)), [])
        self.assertEqual(hsp.parse_streams(bytes(64)), [])

    def test_label_of_the_question_is_a_sacl_alone(self):
        found = hsp.parse_security(hsp.DESCRIPTOR_OF_LABEL)
        label = bytes((0x11, 0, 20, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 16, 0, 0x20, 0, 0))  # S-1-16-8192
        self.assertEqual((found.labels, found.auditable), ((label,), True))
        self.assertEqual((found.owner, found.group, found.access), (b"", b"", None))

    def test_path_of_a_share_is_not_local(self):
        for root, is_local in (("\\\\?\\C:\\out\\", True), ("\\\\?\\z:\\", True),
                               ("\\\\?\\Volume{7e7c2b2a-0000-0000-0000-100000000000}\\out\\", True),
                               ("\\\\?\\UNC\\server\\share\\", False), ("\\\\?\\UNC\\C:\\share\\", False),
                               ("\\\\server\\share\\", False), ("C:\\out\\", False), ("", False)):
            with self.subTest(root):
                self.assertIs(hsp.is_local_root(root), is_local)

    def test_name_of_a_rename_is_laid_out_as_windows_reads_it(self):
        target = "\\\\?\\C:\\out\\\U0001F600.bin"
        info, size = hsp.rename_info(target, 3)
        name = target.encode("utf-16-le")
        pointer = ctypes.sizeof(ctypes.c_void_p)
        # sizeof(FILE_RENAME_INFO), which has room for one character, and the name.
        self.assertEqual(size, 2 * pointer + 8 + len(name))
        self.assertGreaterEqual(len(bytes(info)), size)
        data = bytes(info)[:size]
        self.assertEqual(struct.unpack_from("<I", data)[0], 3)
        self.assertEqual(data[pointer:2 * pointer], bytes(pointer))  # no RootDirectory
        self.assertEqual(struct.unpack_from("<I", data, 2 * pointer)[0], len(name))
        self.assertEqual(data[2 * pointer + 4:], name + bytes(size - 2 * pointer - 4 - len(name)))

    def test_change_right_before_the_rename_is_given_to_the_new_file_or_told(self):
        before = hsp.FileState(1, 2, 3, 4, 0x20)
        old = hsp.parse_security(descriptor(0x4, SYSTEM_SID, EVERYONE_SID, access=windows_acl(*self.ENTRIES)))
        changed = old._replace(access=(self.ENTRIES[0],))

        def check(now=old, gets=None, state=before, fails=()):
            """Run the check, where the old file says now, and the new one says gets after it is given that."""
            folder = hsp.WindowsOutputFolder.__new__(hsp.WindowsOutputFolder)
            given = []

            def security(descriptor, shown):
                if descriptor in fails:
                    raise OSError(0, "no")
                return now if descriptor == "held" else gets or (given[-1] if given else old)

            def tell(descriptor, shown):
                if "tell" in fails:
                    raise OSError(0, "no")
                return state, 5

            def give(descriptor, wanted, shown):
                if "give" in fails:
                    raise OSError(0, "no")
                given.append(wanted)

            folder._security, folder._give_access = security, give
            folder._tell = tell
            folder._check_last_moment("new", "held", old, before, "b.bin")
            return given

        self.assertEqual(check(), [])
        self.assertEqual(check(changed), [changed])
        # The folder gave the new file audit entries, which the old one doesn't have.
        self.assertEqual(check(changed, gets=changed._replace(auditable=True)), [changed])
        security = "the owner, the access list or the audit entries of"
        for what, options in (
            (security, {"now": changed, "fails": ("give",)}),
            (security, {"now": changed._replace(owner=EVERYONE_SID), "gets": old}),
            # Even when the new file has some too, since they can't be compared.
            (security, {"now": old._replace(auditable=True), "gets": old._replace(auditable=True)}),
            ("the content of", {"state": before._replace(size=9)}),
            ("the content of", {"state": before._replace(written=9)}),
            ("the old one couldn't be read again", {"fails": ("held",)}),
            ("the old one couldn't be read again", {"fails": ("tell",)}),
            ("the old one couldn't be read again", {"now": None}),
        ):
            with self.subTest(options), self.assertRaisesRegex(hsp.HspError, f"new file is in place, but {what}"):
                check(**options)

    def test_file_system_that_takes_no_access_list_leaves_it_to_the_reading_back(self):
        folder = hsp.WindowsOutputFolder.__new__(hsp.WindowsOutputFolder)
        folder._words = lambda data: data
        folder._handle = lambda descriptor: descriptor
        folder._error = lambda path, code=None: OSError(0, f"error {code}", path)
        folder.api = SimpleNamespace(SetKernelObjectSecurity=lambda *args: 0)
        security = hsp.parse_security(self.sample())
        for code in (1, 50, 5, 1307):
            folder.ctypes = SimpleNamespace(get_last_error=lambda: code)
            with self.subTest(code=code):
                if code in (1, 50):
                    folder._give_access(0, security, "b.bin")
                    continue
                with self.assertRaisesRegex(OSError, f"error {code}"):
                    folder._give_access(0, security, "b.bin")

    def test_file_system_that_does_not_know_reparse_points_is_asked_for_the_attributes(self):
        folder = hsp.WindowsOutputFolder.__new__(hsp.WindowsOutputFolder)
        folder._handle = lambda descriptor: descriptor
        folder._error = lambda path, code=None: OSError(0, f"error {code}", path)
        folder.api = SimpleNamespace(GetFileInformationByHandleEx=lambda *args: 0)
        for code, attributes, outcome in (
            (87, 0x20, None), (87, 0x10, "a folder is there"),
            # Only who has no reparse points can fail to know them, and nothing tells what this one leads to.
            (87, 0x400, "error 87"), (87, 0x420, "error 87"), (87, None, "error 87"),
            (1, 0x20, "error 1"), (5, 0x20, "error 5"), (50, 0x20, "error 50"),
        ):
            last = [code]
            folder.ctypes = SimpleNamespace(c_uint32=ctypes.c_uint32, sizeof=ctypes.sizeof, get_last_error=lambda: last[0])

            def basic_info(function, descriptor):
                last[0] = 0 if attributes is not None else 6
                return None if attributes is None else SimpleNamespace(attributes=attributes)

            folder._basic_info = basic_info
            with self.subTest(code=code, attributes=attributes):
                if outcome is None:
                    folder._require_file(0, "b.bin")
                    continue
                with self.assertRaisesRegex((OSError, hsp.HspError), outcome):
                    folder._require_file(0, "b.bin")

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

            getxattr = os.getxattr

            def unreadable(file, name, **options):
                if name == "user.comment":
                    raise refused
                return getxattr(file, name, **options)

            for what, patches in (
                ("owner", [mock.patch.object(hsp.OutputFolder, "_open_old", of_another_user),
                           mock.patch.object(hsp.os, "fchown", side_effect=refused)]),
                ("user.comment", [mock.patch.object(hsp.os, "setxattr", side_effect=refused)]),
                ("user.comment", [mock.patch.object(hsp.os, "getxattr", side_effect=unreadable)]),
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

        @unittest.skipUnless(sys.platform in ("linux", "darwin"), "only asked on Linux and macOS")
        def test_file_on_a_mount_that_does_not_tell_is_only_written_when_it_is_new(self):
            asks = "linux_mount" if sys.platform == "linux" else "mac_mount"
            files = [("b.bin", NEW), ("c.bin", NEW), ("new.bin", NEW)]
            for mount, reason in ((hsp.Mount("cifs", "rw"), "as on a mount of the type cifs"),
                                  (hsp.Mount("apfs", "noowners"), "as on a mount with noowners"),
                                  (hsp.Mount("smbfs", "noowners"), "as on a mount of the type smbfs"),
                                  (None, "since the system doesn't tell what is mounted there")):
                with self.subTest(reason), mock.patch.object(hsp, asks, return_value=mount) as asked:
                    for name in ("b.bin", "c.bin"):
                        (self.out / name).write_bytes(OLD)
                    (self.out / "new.bin").unlink(missing_ok=True)
                    self.assertEqual(self.inside(files=files[2:])[0], 0)
                    self.assertEqual(((self.out / "new.bin").read_bytes(), asked.call_count), (NEW, 0))
                    for name in ("b.bin", "c.bin"):
                        code, _, err = self.inside(files=[(name, NEW)])
                        self.assertEqual(code, 2)
                        self.assertIn(f"{name}: this folder doesn't tell whether the old one has an owner, access lists", err)
                        self.assertIn(reason, err)
                        self.assertEqual((self.out / name).read_bytes(), OLD)
                    self.assert_no_leftover()

        @unittest.skipUnless(sys.platform == "linux", "only Linux has /proc")
        def test_mount_that_this_process_does_not_see_is_asked_of_the_first_one(self):
            found, real_open = hsp.Mount("ext4", "rw"), open
            folder = os.open(self.out, os.O_RDONLY)
            self.addCleanup(os.close, folder)
            with mock.patch.object(hsp, "mount_of", side_effect=[None, found]), \
                    mock.patch("builtins.open", side_effect=lambda path, *args, **options: real_open(
                        path.replace("/proc/1/", "/proc/self/"), *args, **options)) as opened:
                self.assertEqual(hsp.linux_mount(folder), found)
            self.assertEqual([call.args[0] for call in opened.call_args_list],
                             [f"/proc/self/fdinfo/{folder}", "/proc/self/mountinfo", "/proc/1/mountinfo"])

        @unittest.skipUnless(sys.platform in ("linux", "darwin"), "only asked on Linux and macOS")
        def test_mount_is_asked_for_once(self):
            asks = "linux_mount" if sys.platform == "linux" else "mac_mount"
            names = ("b.bin", "c.bin")
            for name in names:
                (self.out / name).write_bytes(OLD)
            with mock.patch.object(hsp, asks, side_effect=getattr(hsp, asks)) as asked:
                self.assertEqual(self.inside(files=[(name, NEW) for name in names])[0], 0)
            self.assertEqual(asked.call_count, 1)
            self.assertEqual([(self.out / name).read_bytes() for name in names], [NEW, NEW])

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
    ZONE = b"[ZoneTransfer]\r\nZoneId=3\r\n"
    # An audit entry of a file itself, for who writes to it, and one that a folder gives to each file made in it.
    OWN_AUDIT, FOLDER_AUDIT = "S:(AU;SAFA;WD;;;BU)", "S:(AU;OICISAFA;FA;;;WD)"
    CREATED = (1_000_000_000 + 11_644_473_600) * 10_000_000  # a FILETIME of 2001

    class WindowsFiles:
        """What the tests of Windows ask about a file and do to it."""

        def command(self, *args):
            done = subprocess.run(args, capture_output=True, timeout=60)
            self.assertEqual(done.returncode, 0, f"{args} failed: {done.stdout!r} {done.stderr!r}")

        def dacl(self, path):
            """The DACL of a file as SDDL, which icacls writes in UTF-16."""
            saved = self.base / "saved.acl"
            self.command("icacls", str(path), "/save", str(saved))
            return saved.read_bytes().decode("utf-16").splitlines()[1]

        @contextlib.contextmanager
        def opened(self, path, access):
            """The file at path, open by the calls that the tool makes."""
            folder = hsp.WindowsOutputFolder(str(self.out), os.stat(self.out))
            with contextlib.closing(folder), folder._opened() as opened:
                yield folder, folder._open(opened, str(path), access)

        def security(self, path):
            with self.opened(path, hsp.READ_CONTROL | hsp.FILE_READ_ATTRIBUTES) as (folder, file):
                return folder._security(file, str(path))

        def created(self, path, when=None):
            """The creation time of a file, after setting it when one is given."""
            with self.opened(path, hsp.FILE_READ_ATTRIBUTES | 0x100) as (folder, file):  # FILE_WRITE_ATTRIBUTES
                if when:
                    folder._give_creation_time(file, when, str(path))
                return folder._tell(file, str(path))[1]

        def dotnet(self, script):
            """What a script of Windows PowerShell prints. It only uses .NET, since the modules, as the one of Get-Acl,
            aren't found when PowerShell 7 started the tests."""
            done = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-Command",
                                   f"$ErrorActionPreference = 'Stop'; {script}"], capture_output=True, timeout=60)
            self.assertEqual(done.returncode, 0, done.stderr)
            return done.stdout.decode().strip()

        def audit(self, path, entries):
            """Give a file or a folder these audit entries, which takes an administrator."""
            kind = "Directory" if os.path.isdir(path) else "File"
            self.dotnet(f"$new = New-Object Security.AccessControl.{kind}Security; "
                        f"$new.SetSecurityDescriptorSddlForm('{entries}', 'Audit'); "
                        f"[IO.{kind}]::SetAccessControl('{path}', $new)")

        def audited(self, path):
            """The audit entries of a file, which the tool never sees."""
            return self.dotnet(f"[IO.File]::GetAccessControl('{path}', 'Audit').GetSecurityDescriptorSddlForm('Audit')")

        def write_stream(self, name, data, path=None):
            with open(f"{path or self.file}:{name}", "wb") as output:
                output.write(data)

        def read_stream(self, name, path=None):
            with open(f"{path or self.file}:{name}", "rb") as source:
                return source.read()

    class WindowsExtraction(WindowsFiles, ExtractCase):
        """Links, permissions and metadata of Windows. These run the tool."""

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

        def test_file_that_can_be_audited_is_refused_and_keeps_its_audit_entries(self):
            def low():
                self.command("icacls", str(self.file), "/setintegritylevel", "Low")

            for name, from_folder, changes in (
                ("its own", False, [lambda: self.audit(self.file, OWN_AUDIT)]),
                ("of the folder", True, []),
                ("a label too", True, [low]),
                ("its own and a label", False, [lambda: self.audit(self.file, OWN_AUDIT), low]),
            ):
                with self.subTest(name):
                    shutil.rmtree(self.out)
                    self.out.mkdir()
                    if from_folder:
                        self.audit(self.out, FOLDER_AUDIT)
                    self.file.write_bytes(OLD)
                    for change in changes:
                        change()
                    before = self.audited(self.file)
                    self.assertIn("(AU;", before)
                    result = self.extract()
                    self.assert_refused(result)
                    self.assertIn("has an integrity label" if low in changes else "has a SACL whose entries", result[2])
                    self.assertEqual(self.file.read_bytes(), OLD)
                    self.assertEqual(self.audited(self.file), before)
                    self.assert_no_leftover()

        def test_file_without_audit_entries_is_replaced_in_a_folder_that_gives_them(self):
            plain = self.base / "plain"
            plain.write_bytes(OLD)
            self.audit(self.out, FOLDER_AUDIT)
            os.rename(plain, self.file)
            self.assertEqual(self.audited(self.file), "")
            code, _, err = self.extract([("b.bin", NEW), ("new.bin", NEW)])
            self.assertEqual(code, 0, err)
            for path in (self.file, self.out / "new.bin"):
                self.assertEqual(path.read_bytes(), NEW)
                self.assertIn("(AU;ID", self.audited(path))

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
            streams = {"Zone.Identifier": ZONE, "note": b"kept", "empty": b""}
            for name, content in streams.items():
                self.write_stream(name, content)
            # Everyone, by the number that every language of Windows has for it.
            self.command("icacls", str(self.file), "/grant", "*S-1-1-0:(R)")
            self.created(self.file, CREATED)
            self.command("compact", "/C", "/Q", str(self.file))
            self.command("attrib", "+H", "+S", "+I", str(self.file))
            kept = (stat.FILE_ATTRIBUTE_HIDDEN | stat.FILE_ATTRIBUTE_SYSTEM | stat.FILE_ATTRIBUTE_NOT_CONTENT_INDEXED |
                    stat.FILE_ATTRIBUTE_COMPRESSED)
            self.assertEqual(os.stat(self.file).st_file_attributes & kept, kept)
            acl_before = self.dacl(self.file)
            code, _, err = self.extract()
            self.assertEqual(code, 0, err)
            self.assertEqual(self.file.read_bytes(), NEW)
            self.assertEqual(self.dacl(self.file), acl_before)
            self.assertEqual({name: self.read_stream(name) for name in streams}, streams)
            self.assertEqual(os.stat(self.file).st_file_attributes & kept, kept)
            self.assertEqual(self.created(self.file), CREATED)
            self.assert_no_leftover()

    class WindowsSteps(WindowsFiles, StepCase):
        """Changes made between two steps of the Python code on Windows. They don't run the executable."""

        def calls(self, **replaced):
            """Replace functions of Windows that the tool calls."""
            api = SimpleNamespace(**vars(hsp.windows_api()))
            for name, function in replaced.items():
                setattr(api, name, function)
            return mock.patch.object(hsp, "windows_api", lambda: api)

        def at_the_rename(self, action):
            """Run action once, right before the new file gets its name."""
            api, done = hsp.windows_api(), []

            def call(handle, information, *args):
                if information in (hsp.FILE_RENAME_INFO, hsp.FILE_RENAME_INFO_EX) and not done:
                    done.append(True)
                    action()
                return api.SetFileInformationByHandle(handle, information, *args)

            return self.calls(SetFileInformationByHandle=call)

        def handle_count(self):
            from ctypes import wintypes

            kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
            kernel32.GetCurrentProcess.restype = wintypes.HANDLE
            kernel32.GetProcessHandleCount.argtypes = [wintypes.HANDLE, ctypes.c_void_p]
            count = wintypes.DWORD()
            self.assertTrue(kernel32.GetProcessHandleCount(kernel32.GetCurrentProcess(), ctypes.byref(count)))
            return count.value

        def temporary(self):
            return next(self.out.glob(".hsp-unpack-*.part"))

        def fresh(self):
            """A file as it was before anything was extracted over it."""
            if self.file.exists():
                self.command("attrib", "-H", str(self.file))
                self.file.unlink()
            self.file.write_bytes(OLD)

        def test_folder_and_the_one_above_cannot_be_renamed_while_a_file_is_written(self):
            out = self.base / "parent" / "out"
            out.mkdir(parents=True)
            api = hsp.windows_api()
            renamed, tried = [], []

            def rename_first(path, access, share, security, disposition, *rest):
                # Before the new file is created, no file of the folder is open, so only the held folder is in the way.
                if disposition == hsp.CREATE_NEW:
                    for folder in (out, out.parent):
                        tried.append(folder.name)
                        try:
                            os.rename(folder, f"{folder}-moved")
                        except OSError:
                            continue
                        renamed.append(folder.name)
                        os.rename(f"{folder}-moved", folder)
                return api.CreateFileW(path, access, share, security, disposition, *rest)

            with self.calls(CreateFileW=rename_first):
                code, _, err = self.inside(target=out)
            self.assertEqual(code, 0, err)
            self.assertEqual(tried, ["out", "parent"])
            self.assertEqual(renamed, [], "the held folder didn't stop these from being renamed")

        def test_temporary_file_that_lands_elsewhere_is_refused(self):
            real = hsp.WindowsOutputFolder._final_path
            seen = []

            def elsewhere(folder, handle, *volumes):
                seen.append(handle)
                return real(folder, handle, *volumes) if handle == folder.folder else "\\\\?\\C:\\elsewhere\\file"

            with mock.patch.object(hsp.WindowsOutputFolder, "_final_path", elsewhere):
                self.assert_refused(self.inside())
            self.assertGreater(len(seen), 1)
            self.assertEqual(os.listdir(self.out), [])

        def test_volume_whose_device_has_another_name_is_judged_by_its_letter(self):
            api = hsp.windows_api()
            asked = []

            def final_path(handle, buffer, size, volume):
                asked.append(volume)
                if volume != hsp.VOLUME_NAME_NT:
                    return api.GetFinalPathNameByHandleW(handle, buffer, size, volume)
                buffer.value = f"\\Device\\{len(asked)}\\file"
                return len(buffer.value)

            self.file.write_bytes(OLD)
            with self.calls(GetFinalPathNameByHandleW=final_path):
                code, _, err = self.inside()
            self.assertEqual((code, self.file.read_bytes()), (0, NEW), err)
            self.assertIn(hsp.VOLUME_NAME_NT, asked)

        def test_folder_without_a_final_path_is_refused(self):
            with mock.patch.object(hsp.WindowsOutputFolder, "_final_path", return_value=None):
                code, _, err = self.inside()
            self.assertEqual(code, 2, err)
            self.assertIn("no final path", err)
            self.assertEqual(os.listdir(self.out), [])

        def test_file_that_windows_encrypts_is_refused_before_anything_is_written(self):
            self.file.write_bytes(OLD)
            real = hsp.WindowsOutputFolder._tell

            def encrypted(folder, file, shown):
                state, created = real(folder, file, shown)
                return state._replace(attributes=state.attributes | hsp.ATTRIBUTE_ENCRYPTED), created

            # Not every Windows encrypts files, so the attribute is given to a common one here.
            with mock.patch.object(hsp.WindowsOutputFolder, "_tell", encrypted), \
                    mock.patch.object(hsp.WindowsOutputFolder, "_temporary") as temporary:
                result = self.inside()
            self.assert_refused(result)
            self.assertIn("a file that Windows encrypts", result[2])
            temporary.assert_not_called()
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

            def another():
                os.rename(self.file, self.base / "aside")
                self.file.write_bytes(b"someone else's")

            def run(*command):
                return lambda: self.command(command[0], str(self.file), *command[1:])

            for what, change, content in (
                ("content", append, OLD + b"more"),
                ("attributes", lambda: self.command("attrib", "+H", str(self.file)), OLD),
                ("one more entry", run("icacls", "/grant", "*S-1-1-0:(R)"), OLD),
                ("entries of its own", run("icacls", "/inheritance:d"), OLD),
                ("owner", run("icacls", "/setowner", "*S-1-5-18"), OLD),
                ("audit entries", lambda: self.audit(self.file, OWN_AUDIT), OLD),
                ("another file", another, b"someone else's"),
                ("removed", lambda: os.rename(self.file, self.base / "gone"), None),
            ):
                with self.subTest(what):
                    self.fresh()
                    with self.before(hsp.os, "write", change):
                        result = self.inside()
                    self.assert_refused(result)
                    self.assertIn("the output changed", result[2])
                    self.assertEqual(self.file.read_bytes() if self.file.exists() else None, content)
                    self.assert_no_leftover()

        def test_owner_or_access_list_that_cannot_be_given_at_creation_refuses_the_replacement(self):
            api = hsp.windows_api()
            # ERROR_INVALID_OWNER and ERROR_PRIVILEGE_NOT_HELD
            for code, what in ((1307, "owner"), (1314, "access list")):
                def create(path, access, share, security, *rest):
                    if security and path.endswith(".part"):
                        ctypes.set_last_error(code)
                        return hsp.INVALID_HANDLE
                    return api.CreateFileW(path, access, share, security, *rest)

                with self.subTest(code=code):
                    self.file.write_bytes(OLD)
                    with self.calls(CreateFileW=create):
                        result = self.inside()
                    self.assert_refused(result)
                    self.assertIn(f"keep the {what} of the old one", result[2])
                    self.assertEqual(self.file.read_bytes(), OLD)
                    self.assert_no_leftover()

        def test_every_file_for_the_place_of_an_old_one_has_its_list_from_its_creation(self):
            """Who the folder lets change the lists of its files could otherwise open the new one before it gets its
            own."""
            api, born, denials = hsp.windows_api(), [], []

            def create(path, access, share, security, disposition, *rest):
                # The other new file is the one that asks for audit entries, which gets no content.
                if disposition != hsp.CREATE_NEW or not path.endswith(".part"):
                    return api.CreateFileW(path, access, share, security, disposition, *rest)
                if denials:
                    born.append("denied with a descriptor" if security else "denied without one")
                    denials.pop()
                    ctypes.set_last_error(5)  # ERROR_ACCESS_DENIED
                    return hsp.INVALID_HANDLE
                made = api.CreateFileW(path, access, share, security, disposition, *rest)
                if made != hsp.INVALID_HANDLE:
                    born.append(self.security(path).access)
                return made

            def extract(denied):
                born.clear()
                denials[:] = [True] * denied
                with self.calls(CreateFileW=create), mock.patch.object(hsp, "write_all", wraps=hsp.write_all) as write:
                    return self.inside(), write.call_count

            # One that the folder gives its list, and one with another.
            for name, *change in (("of the folder",), ("its own", "/grant", "*S-1-1-0:(R)")):
                with self.subTest(name):
                    self.fresh()
                    if change:
                        self.command("icacls", str(self.file), *change)
                    before = self.security(self.file)
                    # The file can have an entry twice, as its own and from the folder, and Windows keeps one of them.
                    entries = tuple(dict.fromkeys(hsp.own_entries(before.access)))
                    for denied in (0, 2):  # the second as for a name whose file was just being removed
                        (code, _, err), written = extract(denied)
                        self.assertEqual((code, written), (0, 1), err)
                        self.assertEqual(born, ["denied with a descriptor"] * denied + [entries])
                        self.assertEqual(self.file.read_bytes(), NEW)
                        self.assertTrue(hsp.is_same_security(self.security(self.file), before))
                        self.file.write_bytes(OLD)
                    result, written = extract(hsp.DENIED_TRIES)
                    self.assert_refused(result)
                    self.assertIn("denies a new file with the owner and the access list of the old one", result[2])
                    self.assertIn("so the old one stays. Extract into another folder", result[2])
                    self.assertEqual((born, written), (["denied with a descriptor"] * hsp.DENIED_TRIES, 0))
                    self.assertEqual(self.file.read_bytes(), OLD)
                    self.assertTrue(hsp.is_same_security(self.security(self.file), before))
                    self.assert_no_leftover()

        def test_name_of_a_removed_file_that_is_still_open_is_passed_over(self):
            api = hsp.windows_api()
            taken = str(self.out / f".hsp-unpack-{os.getpid()}-0.part")
            opening = (hsp.SHARE_ALL, None, hsp.OPEN_EXISTING, 0, None)
            for old in (OLD, None):
                with self.subTest(old=old):
                    self.file.unlink(missing_ok=True)
                    if old:
                        self.file.write_bytes(old)
                        self.command("icacls", str(self.file), "/grant", "*S-1-1-0:(R)")
                        before = self.security(self.file)
                    Path(taken).write_bytes(b"")
                    handle = api.CreateFileW(taken, hsp.DELETE, *opening)
                    self.assertNotEqual(handle, hsp.INVALID_HANDLE)
                    try:
                        remove = ctypes.c_ubyte(1)
                        self.assertTrue(api.SetFileInformationByHandle(handle, hsp.FILE_DISPOSITION_INFO,
                                                                       ctypes.byref(remove), 1))
                        self.assertEqual(api.CreateFileW(taken, hsp.GENERIC_READ, *opening), hsp.INVALID_HANDLE)
                        self.assertEqual(ctypes.get_last_error(), 5)  # ERROR_ACCESS_DENIED
                        code, _, err = self.inside()
                    finally:
                        api.CloseHandle(handle)
                    self.assertEqual(code, 0, err)
                    self.assertEqual(self.file.read_bytes(), NEW)
                    if old:
                        self.assertTrue(hsp.is_same_security(self.security(self.file), before))
                    self.assert_no_leftover()

        def test_folder_that_takes_no_new_file_is_told_after_a_few_names(self):
            api, asked = hsp.windows_api(), []

            def create(path, *rest):
                if path.endswith(".part"):
                    asked.append(path)
                    ctypes.set_last_error(5)  # ERROR_ACCESS_DENIED
                    return hsp.INVALID_HANDLE
                return api.CreateFileW(path, *rest)

            for old in (OLD, None):
                with self.subTest(old=old):
                    asked.clear()
                    self.file.unlink(missing_ok=True)
                    if old:
                        self.file.write_bytes(old)
                    with self.calls(CreateFileW=create):
                        self.assert_refused(self.inside())
                    self.assertEqual(len(set(asked)), hsp.DENIED_TRIES)
                    self.assertEqual(self.file.read_bytes() if self.file.exists() else None, old)
                    self.assert_no_leftover()

        def test_new_content_is_as_closed_as_the_old_file_while_it_is_written(self):
            self.command("icacls", str(self.out), "/grant", "*S-1-1-0:(OI)(CI)(R)")
            self.file.write_bytes(OLD)
            self.command("icacls", str(self.file), "/inheritance:r", "/grant:r", f"{os.environ['USERNAME']}:F")
            seen = []
            with self.before(hsp.os, "write", lambda: seen.append(self.security(self.temporary()))):
                code, _, err = self.inside()
            self.assertEqual(code, 0, err)
            self.assertNotIn(EVERYONE_SID, [entry[8:] for entry in seen[0].access])
            self.assertTrue(hsp.is_same_security(seen[0], self.security(self.file)))

        def test_restricted_file_gets_no_entry_of_the_folder_even_while_it_is_written(self):
            self.command("icacls", str(self.out), "/grant", "*S-1-1-0:(OI)(CI)(R)")
            self.file.write_bytes(OLD)
            self.assertIn(EVERYONE_SID, [entry[8:] for entry in self.security(self.file).access])
            # A DACL of its own with neither SE_DACL_PROTECTED nor SE_DACL_AUTO_INHERITED, to which ReplaceFileW adds
            # the entries of the folder.
            entries = tuple(ace(0, 0, 0x1F01FF, sid) for sid in (SYSTEM_SID, ADMINISTRATORS_SID, OWNER_RIGHTS_SID))
            old = self.security(self.file)._replace(access=entries, protected=False, inherited=False)
            with self.opened(self.file, hsp.READ_CONTROL | hsp.WRITE_DAC) as (folder, file):
                folder._give_access(file, old, str(self.file))
            told = "D:(A;;FA;;;SY)(A;;FA;;;BA)(A;;FA;;;OW)"
            self.assertEqual(self.dacl(self.file), told)
            seen = []
            with self.before(hsp.os, "write", lambda: seen.append(self.security(self.temporary()))):
                code, _, err = self.inside()
            self.assertEqual(code, 0, err)
            self.assertEqual(seen[0].access, entries, "while it was written")
            self.assertTrue(hsp.is_same_security(seen[0], old))
            self.assertTrue(hsp.is_same_security(self.security(self.file), old))
            self.assertEqual(self.dacl(self.file), told)
            self.assertEqual(self.file.read_bytes(), NEW)

        def test_file_with_an_integrity_label_is_refused(self):
            # Windows doesn't tell whether there are audit entries beside the label.
            self.file.write_bytes(OLD)
            self.command("icacls", str(self.file), "/setintegritylevel", "Low")
            before = self.security(self.file)
            self.assertEqual([entry[8:] for entry in before.labels], [LOW_SID])
            result = self.inside()
            self.assert_refused(result)
            self.assertIn("audit entries", result[2])
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assertEqual(self.security(self.file), before)
            self.assert_no_leftover()

        def test_temporary_file_is_open_to_nobody_else(self):
            tried = []

            def meddle():
                part = self.temporary()
                for action in (lambda: part.read_bytes(), lambda: os.rename(part, self.base / "taken"), part.unlink):
                    try:
                        action()
                    except PermissionError:
                        tried.append("refused")
                    else:
                        tried.append("done")

            with self.before(hsp.os, "write", meddle):
                code, _, err = self.inside()
            self.assertEqual(code, 0, err)
            self.assertEqual(tried, ["refused"] * 3)

        def test_new_file_that_is_changed_while_written_is_not_put_in_place(self):
            self.file.write_bytes(OLD)

            def widen():
                part = self.temporary()
                security = self.security(part)
                wider = security._replace(access=security.access + (ace(0, 0, 0x120089, EVERYONE_SID),))
                # Changing an access list asks for no data, so the sharing mode doesn't stand in the way of it.
                with self.opened(part, hsp.READ_CONTROL | hsp.WRITE_DAC) as (folder, file):
                    folder._give_access(file, wider, str(part))

            with self.before(hsp.os, "write", widen):
                result = self.inside()
            self.assert_refused(result)
            self.assertIn("keep the access list of the old one", result[2])
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_access_list_that_changes_at_the_last_moment_is_the_one_that_stays(self):
            for change in (("/grant", "*S-1-1-0:(R)"), ("/inheritance:d",)):
                with self.subTest(change=change):
                    self.fresh()
                    seen = []

                    def meanwhile():
                        self.command("icacls", str(self.file), *change)
                        seen.append(self.dacl(self.file))

                    with self.at_the_rename(meanwhile):
                        code, _, err = self.inside()
                    self.assertEqual(code, 0, err)
                    self.assertEqual(self.file.read_bytes(), NEW)
                    self.assertEqual([self.dacl(self.file)], seen)
                    self.assert_no_leftover()

        def test_change_at_the_last_moment_that_is_lost_is_told(self):
            def append():
                with open(self.file, "ab") as output:
                    output.write(b"more")

            def give_away():
                self.command("icacls", str(self.file), "/setowner", "*S-1-5-18")

            security = "owner, the access list or the audit entries"
            for what, change in (("content", append), (security, give_away),
                                 (security, lambda: self.audit(self.file, OWN_AUDIT))):
                with self.subTest(what):
                    self.fresh()
                    with self.at_the_rename(change):
                        result = self.inside()
                    self.assert_refused(result)
                    self.assertIn(f"the new file is in place, but the {what} of the old one", result[2])
                    self.assertEqual(self.file.read_bytes(), NEW)
                    self.assert_no_leftover()

        def test_old_file_that_cannot_be_read_again_after_the_rename_ends_with_2(self):
            api = hsp.windows_api()
            for name in ("GetKernelObjectSecurity", "GetFileInformationByHandleEx"):
                renamed = []

                def rename(handle, information, *args):
                    done = api.SetFileInformationByHandle(handle, information, *args)
                    if information == hsp.FILE_RENAME_INFO_EX:
                        renamed.append(done)
                    return done

                def read(*args):
                    if renamed:
                        ctypes.set_last_error(5)
                        return 0
                    return getattr(api, name)(*args)

                with self.subTest(name):
                    self.fresh()
                    with self.calls(SetFileInformationByHandle=rename, **{name: read}):
                        result = self.inside()
                    self.assert_refused(result)
                    self.assertIn("the new file is in place, but the old one couldn't be read again", result[2])
                    self.assertEqual(self.file.read_bytes(), NEW)
                    self.assert_no_leftover()

        def test_file_is_not_replaced_where_a_hidden_sacl_would_not_show(self):
            api = hsp.windows_api()

            def as_samba(handle, asked, words, *rest):
                """Without a SACL, and without a word about it, whatever the file has."""
                done = api.GetKernelObjectSecurity(handle, asked, words, *rest)
                if done:
                    fields = (ctypes.c_uint16 * 10).from_buffer(words)
                    fields[1] &= ~hsp.SE_SACL_PRESENT
                    fields[6] = fields[7] = 0
                return done

            def with_the_label(handle, asked, *rest):
                """A label that shows though it isn't asked for tells nothing of an entry that is hidden."""
                return api.GetKernelObjectSecurity(handle, asked | hsp.LABEL_INFORMATION, *rest)

            def no_label(path, access, share, security, disposition, *rest):
                if security:
                    ctypes.set_last_error(hsp.ERROR_PRIVILEGE_NOT_HELD)
                    return hsp.INVALID_HANDLE
                return api.CreateFileW(path, access, share, security, disposition, *rest)

            def not_supported(*args):
                ctypes.set_last_error(50)  # ERROR_NOT_SUPPORTED
                return 0

            def unknown(*args):
                """As Samba answers what it doesn't know of a file system."""
                ctypes.set_last_error(1)  # ERROR_INVALID_FUNCTION
                return 0

            def denied(path, access, share, security, *rest):
                if path.endswith(".audit"):
                    ctypes.set_last_error(5)  # ERROR_ACCESS_DENIED
                    return hsp.INVALID_HANDLE
                return api.CreateFileW(path, access, share, security, *rest)

            def denied_but_made(path, access, share, security, disposition, *rest):
                """As a share of Samba with access lists does."""
                is_denied = security and path.endswith(".audit")
                made = api.CreateFileW(path, access, share, None if is_denied else security, disposition, *rest)
                if is_denied:
                    api.CloseHandle(made)
                    ctypes.set_last_error(5)  # ERROR_ACCESS_DENIED
                    return hsp.INVALID_HANDLE
                return made

            for reason, call in (("", {"GetKernelObjectSecurity": as_samba}), ("", {"GetKernelObjectSecurity": with_the_label}),
                                 ("", {"GetKernelObjectSecurity": as_samba, "DeviceIoControl": unknown}),
                                 ("", {"GetKernelObjectSecurity": not_supported, "DeviceIoControl": unknown}),
                                 (" (", {"CreateFileW": no_label}), (" (", {"CreateFileW": denied_but_made}),
                                 (" (", {"CreateFileW": denied})):
                with self.subTest(call), self.calls(**call):
                    self.file.write_bytes(OLD)
                    before = self.security(self.file)
                    result = self.inside()
                    self.assert_refused(result)
                    self.assertIn(f"this folder doesn't tell whether the old one has audit entries{reason}", result[2])
                    self.assertIn("so the old one stays. Extract into another folder", result[2])
                    self.assertEqual((self.file.read_bytes(), self.security(self.file)), (OLD, before))
                    self.assert_no_leftover()
                    # A new file has nothing to keep.
                    self.file.unlink()
                    code, _, err = self.inside()
                    self.assertEqual((code, self.file.read_bytes()), (0, NEW), err)

        def test_udf_is_only_believed_on_a_volume_of_this_machine(self):
            def as_udf(handle, code, *rest):
                if code == hsp.FSCTL_QUERY_ON_DISK_VOLUME_INFO:
                    return 1
                ctypes.set_last_error(1)  # ERROR_INVALID_FUNCTION
                return 0

            def not_supported(*args):
                ctypes.set_last_error(50)  # ERROR_NOT_SUPPORTED
                return 0

            for is_local in (True, False):
                with self.subTest(is_local=is_local), mock.patch.object(hsp, "is_local_root", return_value=is_local), \
                        self.calls(DeviceIoControl=as_udf, GetKernelObjectSecurity=not_supported):
                    self.file.write_bytes(OLD)
                    code, _, err = self.inside()
                    self.assertEqual((code, self.file.read_bytes()), (0, NEW) if is_local else (2, OLD), err)
                    self.assert_no_leftover()

        def test_name_of_the_question_that_is_denied_for_a_while_is_not_an_answer(self):
            api, denied = hsp.windows_api(), []

            def create(path, *rest):
                if path.endswith(".audit") and len(denied) < 2:
                    # Once for the file itself, and once for the look at whether it was left.
                    denied.append(path)
                    ctypes.set_last_error(5)  # ERROR_ACCESS_DENIED
                    return hsp.INVALID_HANDLE
                return api.CreateFileW(path, *rest)

            self.file.write_bytes(OLD)
            with self.calls(CreateFileW=create):
                code, _, err = self.inside()
            self.assertEqual((code, self.file.read_bytes(), len(denied)), (0, NEW, 2), err)
            self.assert_no_leftover()

        def test_file_of_the_question_has_to_be_in_the_folder(self):
            self.file.write_bytes(OLD)
            real = hsp.WindowsOutputFolder._check_in_folder

            def check(folder, descriptor, shown):
                if folder._final_path(folder._handle(descriptor)).endswith(".audit"):
                    raise hsp.changed_meanwhile(shown)
                return real(folder, descriptor, shown)

            with mock.patch.object(hsp.WindowsOutputFolder, "_check_in_folder", check):
                result = self.inside()
            self.assert_refused(result)
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_folder_is_asked_once_whether_a_hidden_sacl_shows(self):
            api, asked = hsp.windows_api(), []

            def note(handle, information, *rest):
                asked.append(information)
                return api.GetKernelObjectSecurity(handle, information, *rest)

            files = [(f"{number}.bin", NEW) for number in range(3)]
            for name, _ in files:
                (self.out / name).write_bytes(OLD)
            with self.calls(GetKernelObjectSecurity=note):
                code, _, err = self.inside(files)
            self.assertEqual(code, 0, err)
            self.assertEqual(asked.count(hsp.SECURITY_READABLE & ~hsp.LABEL_INFORMATION), 1)
            self.assertEqual({(self.out / name).read_bytes() for name, _ in files}, {NEW})
            self.assertEqual(sorted(os.listdir(self.out)), [name for name, _ in files])

        def test_file_system_that_takes_no_access_list_is_judged_by_what_the_file_has(self):
            def refused(*args):
                ctypes.set_last_error(50)  # ERROR_NOT_SUPPORTED
                return 0

            # As on a file system that takes no list at all, where a new file has what the folder gives, as the old one.
            api = hsp.windows_api()

            def created(path, access, share, security, *rest):
                return api.CreateFileW(path, access, share, None, *rest)

            def statistics(handle, code, given, size, found, *rest):
                self.assertEqual(code, hsp.FSCTL_FILESYSTEM_GET_STATISTICS)
                found[0] = 2  # FILESYSTEM_STATISTICS_TYPE_FAT
                return 1

            self.file.write_bytes(OLD)
            before = self.security(self.file)
            with self.calls(CreateFileW=created, SetKernelObjectSecurity=refused, DeviceIoControl=statistics):
                code, _, err = self.inside()
            self.assertEqual(code, 0, err)
            self.assertTrue(hsp.is_same_security(self.security(self.file), before))
            self.file.unlink()
            # A new file is otherwise created with the entries of the old one as its own, and no mark.
            self.file.write_bytes(OLD)
            with self.calls(SetKernelObjectSecurity=refused):
                result = self.inside()
            self.assert_refused(result)
            self.assertIn("keep the access list of the old one", result[2])
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_link_or_folder_that_comes_at_the_last_moment_is_not_followed(self):
            outside = self.base / "outside"
            outside.write_bytes(OLD)

            def link():
                if self.file.exists():
                    os.rename(self.file, self.base / "moved")
                os.symlink(outside, self.file)

            self.file.write_bytes(OLD)
            with self.at_the_rename(link):
                code, _, err = self.inside()
            self.assertEqual((code, self.file.is_symlink(), self.file.read_bytes()), (0, False, NEW), err)
            self.assertEqual(outside.read_bytes(), OLD)
            # A new name is never taken from what appeared there.
            self.file.unlink()
            with self.at_the_rename(link):
                result = self.inside()
            self.assert_refused(result)
            self.assertIn("the output changed", result[2])
            self.assertTrue(self.file.is_symlink())
            self.assertEqual(outside.read_bytes(), OLD)
            self.assert_no_leftover()
            self.file.unlink()

            def folder():
                os.rename(self.file, self.base / "moved again")
                self.file.mkdir()

            self.file.write_bytes(OLD)
            with self.at_the_rename(folder):
                self.assert_refused(self.inside())
            self.assertTrue(self.file.is_dir())
            self.assert_no_leftover()

        def test_file_system_that_does_not_replace_an_open_file_is_written(self):
            api = hsp.windows_api()

            def call(handle, information, *args):
                if information == hsp.FILE_RENAME_INFO_EX:
                    ctypes.set_last_error(50)  # ERROR_NOT_SUPPORTED, as on FAT
                    return 0
                # Without POSIX semantics, NTFS too only replaces a file that nothing has open.
                return api.SetFileInformationByHandle(handle, information, *args)

            self.file.write_bytes(OLD)
            self.command("icacls", str(self.file), "/grant", "*S-1-1-0:(R)")
            before = self.dacl(self.file)
            with self.calls(SetFileInformationByHandle=call):
                code, _, err = self.inside()
            self.assertEqual(code, 0, err)
            self.assertEqual((self.file.read_bytes(), self.dacl(self.file)), (NEW, before))
            self.assert_no_leftover()

        def test_change_before_the_old_file_is_closed_leaves_it(self):
            # Where a file that is open can't be replaced, nothing can be given or told after the exchange.
            api = hsp.windows_api()
            icacls = functools.partial(self.command, "icacls", str(self.file))
            for name, change in (
                ("owner", lambda: icacls("/setowner", "*S-1-5-18")), ("access list", lambda: icacls("/grant", "*S-1-1-0:(R)")),
                ("audit entries", lambda: self.audit(self.file, OWN_AUDIT)), ("label", lambda: icacls("/setintegritylevel", "Low")),
                ("content", lambda: self.file.write_bytes(b"newer work")),
            ):
                def call(handle, information, *args):
                    if information == hsp.FILE_RENAME_INFO_EX:
                        change()
                        ctypes.set_last_error(50)  # ERROR_NOT_SUPPORTED
                        return 0
                    return api.SetFileInformationByHandle(handle, information, *args)

                with self.subTest(name):
                    self.file.unlink(missing_ok=True)
                    self.file.write_bytes(OLD)
                    with self.calls(SetFileInformationByHandle=call):
                        result = self.inside()
                    self.assert_refused(result)
                    self.assertIn("the output changed", result[2])
                    self.assertEqual(self.file.read_bytes(), b"newer work" if name == "content" else OLD)
                    self.assert_no_leftover()

        def test_what_appears_at_a_new_name_is_not_replaced(self):
            with self.before(hsp.os, "write", lambda: self.file.write_bytes(b"newer work")):
                result = self.inside()
            self.assert_refused(result)
            self.assertIn("the output changed", result[2])
            self.assertEqual(self.file.read_bytes(), b"newer work")
            self.assert_no_leftover()

        def every_call(self, fail, check):
            """Extract over a file once for each call of Windows that it makes, where fail stands for that call. Each
            result goes to check, once it left no temporary file, and no handle stays open."""
            api = hsp.windows_api()
            names = [name for name in vars(api) if name != "CloseHandle"]

            def run(failing):
                made = []

                def wrap(name, real):
                    def call(*args):
                        # What removes the temporary file has a test of its own.
                        if name == "SetFileInformationByHandle" and args[1] == hsp.FILE_DISPOSITION_INFO:
                            return real(*args)
                        made.append(name)
                        return fail(name) if len(made) == failing else real(*args)
                    return call

                self.fresh()
                self.write_stream("Zone.Identifier", ZONE)
                self.command("compact", "/C", "/Q", str(self.file))
                self.command("attrib", "+H", str(self.file))
                with self.calls(**{name: wrap(name, getattr(api, name)) for name in names}):
                    try:
                        result = self.inside()
                    except KeyboardInterrupt:
                        result = None
                return made, result

            made, result = run(0)
            self.assertEqual(result[0], 0, result[2])
            before = self.handle_count()
            for failing, name in enumerate(made, 1):
                with self.subTest(call=failing, function=name):
                    result = run(failing)[1]
                    self.assert_no_leftover()
                    self.assertEqual(self.read_stream("Zone.Identifier"), ZONE)
                    check(result)
            self.assertLess(self.handle_count(), before + len(made) // 2)

        def test_failure_of_any_call_keeps_the_old_file_or_gives_the_whole_new_one(self):
            def fail(name):
                ctypes.set_last_error(5)  # ERROR_ACCESS_DENIED
                return hsp.INVALID_HANDLE if name == "CreateFileW" else 0

            statuses = []

            def check(result):
                code, _, err = result
                statuses.append(code)
                self.assertIn(code, (0, 2), err)
                is_new = not code or "the new file is in place" in err
                self.assertEqual(self.file.read_bytes(), NEW if is_new else OLD, err)

            self.every_call(fail, check)
            # Most calls stop the replacement, and only a few have another way or nothing left to stop.
            self.assertGreater(statuses.count(2), statuses.count(0))

        def test_interruption_before_any_call_leaves_no_handle_and_no_temporary_file(self):
            def interrupt(name):
                raise KeyboardInterrupt

            contents = []

            def check(result):
                self.assertIsNone(result)
                contents.append(self.file.read_bytes())

            self.every_call(interrupt, check)
            # The old file up to the rename, and the new one after it.
            self.assertEqual(set(contents), {OLD, NEW})
            self.assertEqual(contents, sorted(contents, key=NEW.__eq__))

        def test_temporary_file_that_cannot_be_removed_is_told(self):
            api = hsp.windows_api()

            def call(handle, information, *args):
                if information == hsp.FILE_DISPOSITION_INFO:
                    ctypes.set_last_error(5)
                    return 0
                return api.SetFileInformationByHandle(handle, information, *args)

            self.file.write_bytes(OLD)
            with self.calls(SetFileInformationByHandle=call, SetFileTime=lambda *args: 0):
                result = self.inside()
            self.assert_refused(result)
            self.assertIn(".part was left", result[2])
            self.assertEqual(self.file.read_bytes(), OLD)
            self.temporary().unlink()

        def test_no_handle_stays_open(self):
            rounds = 100

            def failing(descriptor, data):
                raise OSError(errno.ENOSPC, os.strerror(errno.ENOSPC))

            (self.out / "folder").mkdir()
            before = self.handle_count()
            for _ in range(rounds):
                self.assertEqual(self.inside()[0], 0)
                with mock.patch.object(hsp, "write_all", failing):
                    self.assertEqual(self.inside()[0], 2)
                self.assertEqual(self.inside([("folder", NEW)])[0], 2)
            self.assertLess(self.handle_count(), before + rounds // 2)

        def test_long_path_is_written(self):
            deep = Path("\\\\?\\" + str(self.base), *["a" * 60] * 5, "\U0001F600")
            os.makedirs(deep)
            self.addCleanup(shutil.rmtree, "\\\\?\\" + str(self.base / ("a" * 60)))
            (deep / "b.bin").write_bytes(OLD)
            code, _, err = self.inside([("b.bin", NEW), ("c", b"new")], deep)
            self.assertEqual(code, 0, err)
            self.assertEqual(((deep / "b.bin").read_bytes(), (deep / "c").read_bytes()), (NEW, b"new"))
            self.assert_no_leftover(deep)


if os.name == "nt" and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted":
    class WindowsVolumes(WindowsFiles, ExtractCase):
        """extract on volumes in virtual disks. They change the machine, so they only run on one of GitHub, which is gone
        after the run. These run the tool."""

        def script(self, *lines):
            script = self.base / "diskpart.txt"
            script.write_text("\n".join(lines) + "\n")
            return "diskpart", "/s", str(script)

        def diskpart(self, *lines):
            self.command(*self.script(*lines))

        @contextlib.contextmanager
        def volume(self, kind):
            """A folder of a new volume."""
            disk = self.base / f"{kind}.vhdx"
            letter = max(set("DEFGHIJKLMNOPQRSTUVWXYZ") - {drive[0] for drive in os.listdrives()})
            self.diskpart(f'create vdisk file="{disk}" maximum=300 type=expandable')
            try:
                self.diskpart(f'select vdisk file="{disk}"', "attach vdisk", "create partition primary",
                              f"format fs={kind} quick", f"assign letter={letter}")
                folder = Path(f"{letter}:\\out")
                folder.mkdir()
                yield folder
            finally:
                # diskpart can crash as it ends, with the disk already detached, so its status isn't looked at here.
                subprocess.run(self.script(f'select vdisk file="{disk}"', "detach vdisk"), capture_output=True)
                self.assertNotIn(f"{letter}:\\", os.listdrives())

        def test_udf_has_no_audit_entries_to_lose(self):
            with self.volume("udf") as folder:
                file = folder / "b.bin"
                for content in (None, OLD):
                    if content:
                        file.write_bytes(content)
                    code, _, err = self.extract(target=folder)
                    self.assertEqual((code, file.read_bytes()), (0, NEW), err)
                self.assertEqual(os.listdir(folder), ["b.bin"])

        def test_fat_and_exfat_get_new_files_and_keep_what_they_hold_of_a_replaced_one(self):
            for kind in ("fat32", "exfat"):
                with self.subTest(kind), self.volume(kind) as folder:
                    file = folder / "b.bin"
                    code, _, err = self.extract(target=folder)
                    self.assertEqual(code, 0, err)
                    self.assertEqual(file.read_bytes(), NEW)

                    file.write_bytes(OLD)
                    before = self.created(file, CREATED)
                    self.command("attrib", "+H", "+S", str(file))
                    code, _, err = self.extract(target=folder)
                    self.assertEqual(code, 0, err)
                    self.assertEqual((file.read_bytes(), self.created(file)), (NEW, before))
                    kept = stat.FILE_ATTRIBUTE_HIDDEN | stat.FILE_ATTRIBUTE_SYSTEM
                    self.assertEqual(file.stat().st_file_attributes & kept, kept)
                    self.command("attrib", "-H", "-S", str(file))

                    file.write_bytes(OLD)
                    with open(file, "rb"):
                        self.assert_refused(self.extract(target=folder))
                    self.command("attrib", "+R", str(file))
                    self.assert_refused(self.extract(target=folder))
                    self.assertEqual(file.read_bytes(), OLD)
                    self.assertEqual(os.listdir(folder), ["b.bin"])


if __name__ == "__main__":
    unittest.main()
