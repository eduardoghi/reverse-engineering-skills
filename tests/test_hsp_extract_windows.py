"""Tests of extract of hsp-unpack on Windows, run as a process of its own, also against another account.

A batch oplock on a named stream of an old file holds the tool when it opens that stream to copy it, which is once the
new file has all of its content and before it gets its name. What is done then, such as killing the tool or trying to
open its temporary file, happens at a known point of a replacement without a change to the tool.

WindowsAccounts makes a local account and a virtual disk, so it only runs on the disposable machines of GitHub. The
tests that act between two steps of the Python code in the test process say so.
"""
import contextlib
import faulthandler
import io
import os
import secrets
import shutil
import signal
import socket
import stat
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

from test_hsp_extract import NEW, OLD, StepCase
from test_hsp_unpack import TOOL, hsp, program

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py

if os.name == "nt":
    import ctypes
    import msvcrt
    from ctypes import wintypes

    from test_hsp_extract import CREATED, FOLDER_AUDIT, WindowsFiles

    DISPOSABLE = os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
    LIMIT = 60  # seconds, only so that a test that goes wrong doesn't hang
    GENERIC_READ, FILE_APPEND_DATA, FILE_LIST_DIRECTORY, FILE_READ_ATTRIBUTES = 0x80000000, 0x4, 0x1, 0x80
    DENIED, NOT_FOUND, SHARING_VIOLATION = 5, 2, 32
    WRITE_DAC = 0x40000
    LOCAL_SERVICE = "S-1-5-19"  # an owner that neither the tests nor their accounts are
    OWNER, GROUP, DACL = 1, 2, 4
    # The owner, the group, the DACL, the integrity label, the resource attributes and the central policy.
    READABLE = OWNER | GROUP | DACL | 0x10 | 0x20 | 0x40
    KEPT = (stat.FILE_ATTRIBUTE_HIDDEN | stat.FILE_ATTRIBUTE_SYSTEM | stat.FILE_ATTRIBUTE_NOT_CONTENT_INDEXED |
            stat.FILE_ATTRIBUTE_COMPRESSED | stat.FILE_ATTRIBUTE_ENCRYPTED)

    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    advapi32 = ctypes.WinDLL("advapi32", use_last_error=True)
    netapi32 = ctypes.WinDLL("netapi32")

    class Overlapped(ctypes.Structure):
        _fields_ = [("internal", ctypes.c_void_p), ("internal_high", ctypes.c_void_p), ("offset", wintypes.DWORD),
                    ("offset_high", wintypes.DWORD), ("event", wintypes.HANDLE)]

    class StreamData(ctypes.Structure):
        _fields_ = [("size", ctypes.c_int64), ("name", ctypes.c_wchar * 296)]

    class Privilege(ctypes.Structure):  # TOKEN_PRIVILEGES with one of them
        _fields_ = [("count", wintypes.DWORD), ("low", wintypes.DWORD), ("high", wintypes.LONG),
                    ("attributes", wintypes.DWORD)]

    class UserInfo(ctypes.Structure):  # USER_INFO_1
        _fields_ = [("name", wintypes.LPWSTR), ("password", wintypes.LPWSTR), ("password_age", wintypes.DWORD),
                    ("privilege", wintypes.DWORD), ("home", wintypes.LPWSTR), ("comment", wintypes.LPWSTR),
                    ("flags", wintypes.DWORD), ("script", wintypes.LPWSTR)]

    class StartupInfo(ctypes.Structure):
        _fields_ = ([("cb", wintypes.DWORD), ("reserved", wintypes.LPWSTR), ("desktop", wintypes.LPWSTR),
                     ("title", wintypes.LPWSTR)] +
                    [(name, wintypes.DWORD) for name in "x y width height columns rows fill flags".split()] +
                    [("show", wintypes.WORD), ("reserved_size", wintypes.WORD), ("reserved_bytes", ctypes.c_void_p),
                     ("input", wintypes.HANDLE), ("output", wintypes.HANDLE), ("error", wintypes.HANDLE)])

    class ProcessInformation(ctypes.Structure):
        _fields_ = [("process", wintypes.HANDLE), ("thread", wintypes.HANDLE), ("process_id", wintypes.DWORD),
                    ("thread_id", wintypes.DWORD)]

    handle, dword, boolean, text, pointer = (wintypes.HANDLE, wintypes.DWORD, wintypes.BOOL, wintypes.LPCWSTR,
                                             ctypes.c_void_p)
    for library, name, result, *arguments in (
        (kernel32, "CreateFileW", handle, text, dword, dword, pointer, dword, dword, handle),
        (kernel32, "ReOpenFile", handle, handle, dword, dword, dword),
        (kernel32, "ReadFile", boolean, handle, pointer, dword, pointer, pointer),
        (kernel32, "GetFileSizeEx", boolean, handle, pointer),
        (kernel32, "CloseHandle", boolean, handle),
        (kernel32, "CreateEventW", handle, pointer, boolean, boolean, text),
        (kernel32, "DeviceIoControl", boolean, handle, dword, pointer, dword, pointer, dword, pointer, pointer),
        (kernel32, "WaitForSingleObject", dword, handle, dword),
        (kernel32, "WaitForMultipleObjects", dword, dword, pointer, boolean, dword),
        (kernel32, "TerminateProcess", boolean, handle, wintypes.UINT),
        (kernel32, "GetExitCodeProcess", boolean, handle, pointer),
        (kernel32, "GetProcessHandleCount", boolean, handle, pointer),
        (kernel32, "GetShortPathNameW", dword, text, wintypes.LPWSTR, dword),
        (kernel32, "FindFirstStreamW", handle, text, ctypes.c_int, pointer, dword),
        (kernel32, "FindNextStreamW", boolean, handle, pointer),
        (kernel32, "FindClose", boolean, handle),
        (kernel32, "LocalFree", pointer, pointer),
        (kernel32, "GetCurrentProcess", handle),
        (advapi32, "OpenProcessToken", boolean, handle, dword, pointer),
        (advapi32, "LookupPrivilegeValueW", boolean, text, text, pointer),
        (advapi32, "AdjustTokenPrivileges", boolean, handle, boolean, pointer, dword, pointer, pointer),
        (advapi32, "GetFileSecurityW", boolean, text, dword, pointer, dword, pointer),
        (advapi32, "SetFileSecurityW", boolean, text, dword, pointer),
        (advapi32, "ConvertSecurityDescriptorToStringSecurityDescriptorW", boolean, pointer, dword, dword, pointer,
         pointer),
        (advapi32, "ConvertStringSecurityDescriptorToSecurityDescriptorW", boolean, text, dword, pointer, pointer),
        (advapi32, "LogonUserW", boolean, text, text, text, dword, dword, pointer),
        (advapi32, "ImpersonateLoggedOnUser", boolean, handle),
        (advapi32, "RevertToSelf", boolean),
        (advapi32, "CreateProcessWithLogonW", boolean, text, text, text, dword, text, wintypes.LPWSTR, dword, pointer,
         text, pointer, pointer),
        (netapi32, "NetUserAdd", dword, text, dword, pointer, pointer),
        (netapi32, "NetUserDel", dword, text, text),
    ):
        function = getattr(library, name)
        function.restype, function.argtypes = result, arguments

    def last_error():
        return ctypes.WinError(ctypes.get_last_error())

    def check(done):
        if not done:
            raise last_error()

    def open_handle(path, access, flags=0x02000000):  # FILE_FLAG_BACKUP_SEMANTICS, which a folder needs
        """A handle of what is at path, shared with everyone, or None and the error."""
        found = kernel32.CreateFileW(str(path), access, 7, None, 3, flags, None)  # OPEN_EXISTING
        if found == hsp.INVALID_HANDLE:
            return None, ctypes.get_last_error()
        return found, 0

    def open_code(path, access=GENERIC_READ):
        """The error of opening a file, or 0 when it opens."""
        found, code = open_handle(path, access)
        if found:
            kernel32.CloseHandle(found)
        return code

    def read_handle(found):
        buffer, size = ctypes.create_string_buffer(4096), wintypes.DWORD()
        if not kernel32.ReadFile(found, buffer, len(buffer), ctypes.byref(size), None):
            return ctypes.get_last_error()
        return buffer.raw[:size.value]

    def sddl(path):
        """What Windows tells about the security of a file, in its own words."""
        needed = wintypes.DWORD()
        advapi32.GetFileSecurityW(str(path), READABLE, None, 0, ctypes.byref(needed))
        found = ctypes.create_string_buffer(needed.value)
        check(advapi32.GetFileSecurityW(str(path), READABLE, found, needed, ctypes.byref(needed)))
        told = ctypes.c_void_p()
        convert = advapi32.ConvertSecurityDescriptorToStringSecurityDescriptorW
        check(convert(found, 1, READABLE, ctypes.byref(told), None))
        try:
            return ctypes.wstring_at(told)
        finally:
            kernel32.LocalFree(told)

    def set_security(path, described, information):
        found = ctypes.c_void_p()
        check(advapi32.ConvertStringSecurityDescriptorToSecurityDescriptorW(described, 1, ctypes.byref(found), None))
        try:
            check(advapi32.SetFileSecurityW(str(path), information, found))
        finally:
            kernel32.LocalFree(found)

    def streams(path):
        """The content of each named stream of a file."""
        data = StreamData()
        search = kernel32.FindFirstStreamW(str(path), 0, ctypes.byref(data), 0)
        if search == hsp.INVALID_HANDLE:
            raise last_error()
        names = [data.name]
        while kernel32.FindNextStreamW(search, ctypes.byref(data)):
            names.append(data.name)
        kernel32.FindClose(search)
        return {name: Path(f"{path}{name}").read_bytes() for name in names if name != "::$DATA"}

    def metadata(path):
        info = os.stat(path)
        created = getattr(info, "st_birthtime_ns", info.st_ctime_ns)
        return sddl(path), info.st_file_attributes & KEPT, streams(path), created

    def short_name(path):
        buffer = ctypes.create_unicode_buffer(32768)
        check(kernel32.GetShortPathNameW(str(path), buffer, len(buffer)))
        return Path(buffer.value)

    def wait_until(condition, what):
        end = time.monotonic() + LIMIT
        while not condition():
            if time.monotonic() > end:
                raise AssertionError(f"waited in vain for {what}")
            time.sleep(0.001)

    class Pause:
        """Holds whoever opens the named stream "pause" of a file, until the pause is released. The test is held too if
        it opens that stream meanwhile."""

        def __init__(self, path):
            # Whoever opens the stream while the pause holds it waits too, the test as well.
            # A batch oplock asks for a handle that is overlapped and that is the only one of the stream.
            self.handle, code = open_handle(f"{path}:pause", GENERIC_READ, 0x40000000)  # FILE_FLAG_OVERLAPPED
            if code:
                raise ctypes.WinError(code)
            self.overlapped = Overlapped(event=kernel32.CreateEventW(None, True, False, None))
            returned = wintypes.DWORD()

            def granted():
                done = kernel32.DeviceIoControl(self.handle, 0x90008, None, 0, None, 0, ctypes.byref(returned),
                                                ctypes.byref(self.overlapped))  # FSCTL_REQUEST_BATCH_OPLOCK
                code = ctypes.get_last_error()
                if done or code not in (997, 300):  # ERROR_IO_PENDING, ERROR_OPLOCK_NOT_GRANTED
                    raise ctypes.WinError(code)
                return code == 997

            wait_until(granted, "the oplock")

        def wait(self, process):
            """Wait until the process is held."""
            either = (wintypes.HANDLE * 2)(self.overlapped.event, int(process._handle))
            found = kernel32.WaitForMultipleObjects(2, either, False, LIMIT * 1000)
            if found:
                out, err = process.communicate(timeout=LIMIT) if found == 1 else (b"", b"")
                raise AssertionError(f"the tool wasn't held, {found}: {process.returncode} {out!r} {err!r}")

        def release(self):
            if self.handle:
                kernel32.CloseHandle(self.handle)
                kernel32.CloseHandle(self.overlapped.event)
                self.handle = None

    class WindowsProcessCase(WindowsFiles, StepCase):
        """The tool as a process of its own, which a Pause can hold."""

        def setUp(self):
            super().setUp()
            # A call that Windows never answers, such as an open that waits for a pause, can't be given a time limit.
            faulthandler.dump_traceback_later(5 * LIMIT, exit=True)
            self.addCleanup(faulthandler.cancel_dump_traceback_later)

        def pause(self, path):
            """Hold the tool when it copies the streams of the file at path, which has to have one named "pause"."""
            found = Pause(path)
            self.addCleanup(found.release)
            return found

        def add_pause_stream(self, path):
            self.write_stream("pause", b"held", path)

        def start(self, files=(("b.bin", NEW),), target=None, command=None, **options):
            """Start extract. command comes before the arguments of the tool, and is Python with the tool by default."""
            command = command or [sys.executable, TOOL]
            arguments = ["extract", self.write(program(list(files))), str(target or self.out)]
            process = subprocess.Popen([*command, *arguments], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                       env=dict(os.environ, PYTHONIOENCODING="utf-8"), **options)

            def end():
                process.kill()
                process.communicate(timeout=LIMIT)

            self.addCleanup(end)
            return process

        def finish(self, process):
            out, err = process.communicate(timeout=LIMIT)
            return process.returncode, out.decode("utf-8"), err.decode("utf-8").replace(os.linesep, "\n")

        def temporary_files(self, folder=None):
            return sorted((folder or self.out).glob(".hsp-unpack-*.part"))

    class WindowsProcess(WindowsProcessCase):
        """What the tool keeps, refuses and closes. These run the tool."""

        def test_no_handle_stays_open_over_many_replacements(self):
            files = [(f"f{number:03}", b"new %d" % number) for number in range(200)]
            for name, _ in files:
                (self.out / name).write_bytes(OLD)
            for name, _ in (files[0], files[-1]):
                self.add_pause_stream(self.out / name)
            first, last = self.pause(self.out / files[0][0]), self.pause(self.out / files[-1][0])
            process = self.start(files)
            counts = []
            for held in (first, last):
                held.wait(process)
                count = wintypes.DWORD()
                check(kernel32.GetProcessHandleCount(int(process._handle), ctypes.byref(count)))
                counts.append(count.value)
                held.release()
            code, _, err = self.finish(process)
            self.assertEqual(code, 0, err)
            self.assertEqual([(self.out / name).read_bytes() for name, _ in files], [content for _, content in files])
            # The same point of the first and of the last replacement, so one handle left by each would be 199 more.
            self.assertLess(counts[1] - counts[0], 20, f"handles at the first and at the last file: {counts}")

        def icacls(self, *arguments):
            return lambda path: self.command("icacls", str(path), *arguments)

        def check_each_is_the_same_after(self, variants):
            """Make a file for each name, apply its changes and extract over all."""
            before = {}
            for name, changes in variants.items():
                path = self.out / name
                path.write_bytes(OLD)
                plain = metadata(path)
                for change in changes:
                    change(path)
                before[name] = metadata(path)
                if changes:
                    self.assertNotEqual(before[name][:3], plain[:3], f"nothing changed for {name}")
            code, _, err = self.finish(self.start([(name, NEW) for name in variants]))
            self.assertEqual(code, 0, err)
            for name in variants:
                with self.subTest(name):
                    self.assertEqual((self.out / name).read_bytes(), NEW)
                    self.assertEqual(metadata(self.out / name), before[name])
            self.assert_no_leftover()

        def test_each_kind_of_owner_access_attribute_and_stream_is_the_same_after(self):
            def on(*arguments):  # a program that takes the file last
                return lambda path: self.command(*arguments, str(path))

            def give(described, information):
                return lambda path: set_security(path, described, information)

            def add_streams(path):
                for name, content in (("Zone.Identifier", b"[ZoneTransfer]\r\nZoneId=3\r\n"), ("note", b"kept" * 5000),
                                      ("empty", b"")):
                    self.write_stream(name, content, path)

            probe = self.base / "probe"
            probe.write_bytes(OLD)
            user = subprocess.run("whoami /user /fo csv /nh", capture_output=True, timeout=LIMIT, check=True)
            user = user.stdout.decode(errors="replace").strip().rsplit(",", 1)[1].strip('"')
            # A new file belongs to the account or to the administrators, and this is the other of the two.
            owner = "S-1-5-32-544" if f"O:{user}" in sddl(probe) else user
            own_list = self.icacls("/inheritance:r", "/grant:r", "*S-1-5-32-544:F", "*S-1-5-18:F")
            variants = {
                "inherited": [],
                "protected": [own_list],
                "copied": [self.icacls("/inheritance:d")],
                "no marks": [give("D:(A;;FA;;;SY)(A;;FA;;;BA)", DACL)],
                "no list": [give("D:NO_ACCESS_CONTROL", DACL)],
                "denies": [self.icacls("/deny", "*S-1-1-0:(X)")],
                "own and denies": [own_list, self.icacls("/deny", "*S-1-5-32-546:(W)")],
                "owner": [self.icacls("/setowner", f"*{owner}")],
                "group": [give("G:BU", GROUP)],
                "attributes": [on("compact", "/C", "/Q"), on("attrib", "+H", "+S", "+I")],
                "streams": [add_streams],
            }
            self.check_each_is_the_same_after(variants)

        def test_file_with_an_integrity_label_of_any_level_is_refused(self):
            # Windows doesn't tell whether there are audit entries beside the label, which a new file wouldn't get.
            for level in ("low", "medium", "high"):
                with self.subTest(level):
                    self.file.write_bytes(OLD)
                    self.icacls("/setintegritylevel", level[0].upper())(self.file)
                    before = metadata(self.file)
                    self.assertIn("(ML;", before[0])
                    result = self.finish(self.start())
                    self.assert_refused(result)
                    self.assertIn("whether it has audit entries too", result[2])
                    self.assertEqual(self.file.read_bytes(), OLD)
                    self.assertEqual(metadata(self.file), before)
                    self.assert_no_leftover()
                    self.file.unlink()

        def test_list_that_denies_changing_it_is_kept(self):
            def deny(path):
                self.command("icacls", str(path), "/deny", "*S-1-1-0:(WDAC)")

            # Of the file itself, and of one that takes nothing from its folder. The list also has an entry for OWNER
            # RIGHTS, without which the owner of a file can change its list whatever it denies.
            for case in ("own", "protected"):
                with self.subTest(case):
                    folder = self.base / case
                    folder.mkdir()
                    self.command("icacls", str(folder), "/grant", "*S-1-3-4:(OI)(CI)F")
                    file = folder / "b.bin"
                    file.write_bytes(OLD)
                    if case == "protected":
                        self.command("icacls", str(file), "/inheritance:d")
                    deny(file)
                    before = metadata(file)
                    self.assertRegex(before[0], r"\(D;[A-Z]*;WD;;;WD\)")  # everyone is denied WRITE_DAC
                    code, _, err = self.finish(self.start(target=folder))
                    self.assertEqual(code, 0, err)
                    self.assertEqual(file.read_bytes(), NEW)
                    self.assertEqual(metadata(file), before)
                    self.assert_no_leftover(folder)

        def test_file_in_a_folder_that_keeps_owners_from_changing_lists_is_refused(self):
            # Windows takes no descriptor for a new file there, and one without it isn't made, also when the folder would
            # give it the list of the old one. A file that isn't there yet has nothing to keep.
            self.command("icacls", str(self.out), "/grant", "*S-1-3-4:(OI)(CI)M")
            self.command("icacls", str(self.out), "/deny", "*S-1-1-0:(OI)(CI)(WDAC)")
            code, _, err = self.finish(self.start())
            self.assertEqual((code, self.file.read_bytes()), (0, NEW), err)
            self.file.write_bytes(OLD)
            before = metadata(self.file)
            result = self.finish(self.start())
            self.assert_refused(result)
            self.assertIn("a new file with the owner and the access list of the old one", result[2])
            self.assertIn("so the old one stays. Extract into another folder", result[2])
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assertEqual(metadata(self.file), before)
            self.assert_no_leftover()

        def test_new_file_has_the_creation_time_before_it_is_in_place(self):
            """The Python code in the test process, to look right before the rename. NTFS can give a name that is taken
            again the creation time that it had, which would hide a time that wasn't given."""
            self.file.write_bytes(OLD)
            self.created(self.file, CREATED)
            born = os.stat(self.file).st_birthtime_ns
            api = hsp.windows_api()
            seen = []

            def rename(found, information, *arguments):
                if information == hsp.FILE_RENAME_INFO_EX:
                    seen.append(os.stat(next(self.out.glob(".hsp-unpack-*.part"))).st_birthtime_ns)
                return api.SetFileInformationByHandle(found, information, *arguments)

            changed = type(api)(**{**vars(api), "SetFileInformationByHandle": rename})
            with mock.patch.object(hsp, "windows_api", lambda: changed):
                code, _, err = self.inside()
            self.assertEqual(code, 0, err)
            self.assertEqual(seen, [born])

        def test_file_with_an_empty_access_list_is_refused(self):
            self.file.write_bytes(OLD)
            set_security(self.file, "D:P", DACL)
            before = sddl(self.file)
            self.assertRegex(before, r"D:[PARI]*(S:|$)")  # a list without any entry
            result = self.finish(self.start())
            self.assert_refused(result)
            self.assertEqual(sddl(self.file), before)
            self.command("icacls", str(self.file), "/reset")
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assert_no_leftover()

        def test_file_in_a_folder_that_windows_encrypts_is_refused(self):
            folder = self.base / "encrypted"
            folder.mkdir()
            file = folder / "b.bin"
            file.write_bytes(OLD)
            made = subprocess.run(["cipher", "/E", str(folder)], capture_output=True, timeout=LIMIT)
            if not os.stat(folder).st_file_attributes & stat.FILE_ATTRIBUTE_ENCRYPTED:
                self.skipTest(f"cipher encrypts nothing here: {made.stdout!r}")
            self.assertFalse(os.stat(file).st_file_attributes & stat.FILE_ATTRIBUTE_ENCRYPTED)
            before = metadata(file)
            result = self.finish(self.start(target=folder))
            self.assert_refused(result)
            self.assertIn("keep the encryption of the old one", result[2])
            self.assertEqual(file.read_bytes(), OLD)
            self.assertEqual(metadata(file), before)
            self.assert_no_leftover(folder)

    class Account:
        """A local account without any privilege. Its password is only held here, and is never printed nor put in the
        arguments of a process."""

        def __init__(self, role=""):
            self.name = f"hspt-{os.getpid():x}{role}"  # names of accounts have up to 20 characters
            # A letter of each kind, a digit and a sign, as the rules for passwords ask. They also refuse one with a part
            # of the name when it has three characters or more, so no three are together.
            self._password = "A!a1-" + secrets.token_bytes(24).hex("-")
            info = UserInfo(self.name, self._password, 0, 1, None, None, 0x10001, None)  # USER_PRIV_USER, never expires
            code = netapi32.NetUserAdd(None, 1, ctypes.byref(info), None)
            if code:
                raise OSError(f"NetUserAdd gives {code} for the account {self.name}")
            self.token = wintypes.HANDLE()
            # LOGON32_LOGON_NETWORK
            if not advapi32.LogonUserW(self.name, ".", self._password, 3, 0, ctypes.byref(self.token)):
                error = last_error()
                self.remove()
                raise error

        def remove(self):
            if self.token:
                kernel32.CloseHandle(self.token)
                self.token = None
            code = netapi32.NetUserDel(None, self.name)
            if code:
                raise OSError(f"LEFT BEHIND, the account {self.name}: NetUserDel gives {code}")

        @contextlib.contextmanager
        def acting(self):
            """Do what is inside as this account, on this thread alone."""
            check(advapi32.ImpersonateLoggedOnUser(self.token))
            try:
                yield
            finally:
                if not advapi32.RevertToSelf():
                    os.abort()  # nothing may go on as somebody else

        def code(self, path, access=GENERIC_READ):
            with self.acting():
                return open_code(path, access)

        def run(self, arguments, folder):
            """Run a program as this account and return its status and what it wrote."""
            with open(folder / "account.out", "w+b") as out, open(folder / "account.err", "w+b") as err, \
                    open(os.devnull, "rb") as nothing:
                startup = StartupInfo(cb=ctypes.sizeof(StartupInfo), flags=0x100)  # STARTF_USESTDHANDLES
                for field, stream in (("input", nothing), ("output", out), ("error", err)):
                    inherited = msvcrt.get_osfhandle(stream.fileno())
                    os.set_handle_inheritable(inherited, True)
                    setattr(startup, field, inherited)
                made = ProcessInformation()
                line = ctypes.create_unicode_buffer(subprocess.list2cmdline(arguments))
                check(advapi32.CreateProcessWithLogonW(self.name, ".", self._password, 0, arguments[0], line,
                                                       subprocess.CREATE_NO_WINDOW, None, str(folder),
                                                       ctypes.byref(startup), ctypes.byref(made)))
                try:
                    if kernel32.WaitForSingleObject(made.process, LIMIT * 1000):
                        kernel32.TerminateProcess(made.process, 1)
                        raise AssertionError("the program of the other account didn't end")
                    status = wintypes.DWORD()
                    check(kernel32.GetExitCodeProcess(made.process, ctypes.byref(status)))
                finally:
                    kernel32.CloseHandle(made.thread)
                    kernel32.CloseHandle(made.process)
                out.seek(0)
                err.seek(0)
                return status.value, out.read().decode(errors="replace"), err.read().decode(errors="replace")

    @contextlib.contextmanager
    def restore_privilege():
        """SeRestorePrivilege enabled in this process and in the ones that it starts, which an elevated administrator
        can do, and which lets a file be given to another owner."""
        token = wintypes.HANDLE()
        # TOKEN_ADJUST_PRIVILEGES | TOKEN_QUERY
        check(advapi32.OpenProcessToken(kernel32.GetCurrentProcess(), 0x28, ctypes.byref(token)))
        wanted = Privilege(count=1)
        check(advapi32.LookupPrivilegeValueW(None, "SeRestorePrivilege", ctypes.byref(wanted, Privilege.low.offset)))

        def set_to(attributes):
            wanted.attributes = attributes
            done = advapi32.AdjustTokenPrivileges(token, False, ctypes.byref(wanted), 0, None, None)
            code = ctypes.get_last_error()  # ERROR_NOT_ALL_ASSIGNED comes with success
            if not done or code:
                raise ctypes.WinError(code)

        try:
            set_to(2)  # SE_PRIVILEGE_ENABLED
            yield
            set_to(0)
        finally:
            kernel32.CloseHandle(token)

    class Watcher:
        """Tries all the time, as another account, to open the files of a folder and their data streams."""

        def __init__(self, account, folder, wanted):
            self.account, self.folder, self.wanted = account, folder, wanted
            self.tried = Counter()  # by whether it is a temporary file and by the error, where 0 opened it
            self.rounds, self.failure, self.done = 0, None, threading.Event()
            self.thread = threading.Thread(target=self.watch)

        def watch(self):
            try:
                with self.account.acting():
                    while not self.done.is_set():
                        for name in os.listdir(self.folder):
                            if self.wanted(name):
                                for path in (f"{self.folder}\\{name}", f"{self.folder}\\{name}::$DATA"):
                                    self.tried[name.endswith(".part"), open_code(path)] += 1
                        self.rounds += 1
            except BaseException as error:
                self.failure = error

        def __enter__(self):
            self.thread.start()
            return self

        def __exit__(self, *error):
            self.done.set()
            self.thread.join(LIMIT)
            if self.failure:
                raise self.failure

        def look_again(self):
            """Wait for a whole look at the folder that starts from now on."""
            rounds = self.rounds
            wait_until(lambda: self.rounds >= rounds + 2 or self.failure, "the other account to look again")

        def codes(self, temporary):
            return {code for (is_temporary, code) in self.tried if is_temporary == temporary}

    # Runs the tool in a console of its own, where Ctrl+C reaches it and nothing else, and tells through a socket when
    # the signal was delivered to it.
    CTRL_C = """\
import ctypes, runpy, signal, socket, sys, threading
delivered = socket.create_connection(("127.0.0.1", int(sys.argv[1])))
delivered.setblocking(False)
signal.set_wakeup_fd(delivered.fileno())
ctypes.windll.kernel32.SetConsoleCtrlHandler(None, False)  # whoever started this can have left Ctrl+C ignored
def send():
    sys.stdin.buffer.read(1)
    ctypes.windll.kernel32.GenerateConsoleCtrlEvent(0, 0)
threading.Thread(target=send, daemon=True).start()
sys.argv = sys.argv[2:]
runpy.run_path(sys.argv[0], run_name="__main__")
"""

    @unittest.skipUnless(DISPOSABLE, "makes a local account and a virtual disk, which only the disposable machines of "
                                     "GitHub are given")
    class WindowsAccounts(WindowsProcessCase):
        """What a local account without privilege can open and take. Making the account takes an administrator, and
        failing to make it fails the tests."""

        @classmethod
        def setUpClass(cls):
            cls.other = Account()
            cls.addClassCleanup(cls.other.remove)

        def setUp(self):
            super().setUp()
            # A folder of the root of the drive, where the other account reads what the folder gives it.
            self.folder = tempfile.TemporaryDirectory(dir=os.environ["SystemDrive"] + "\\", prefix="hsp-accounts-")
            self.addCleanup(self.folder.cleanup)
            self.base = Path(self.folder.name).resolve()
            self.command("icacls", str(self.base), "/inheritance:r", "/grant:r", f"{os.environ['USERNAME']}:(OI)(CI)F",
                         "*S-1-5-18:(OI)(CI)F", "*S-1-5-32-544:(OI)(CI)F", f"{self.other.name}:(OI)(CI)RX")
            self.out = self.base / "out"
            self.out.mkdir()
            self.file = self.out / "b.bin"

        def restrict(self, path, marked=True):
            """Close a file to the other account, which the folder lets read."""
            if marked:
                self.command("icacls", str(path), "/inheritance:r", "/grant:r", f"{os.environ['USERNAME']}:F",
                             "*S-1-5-32-544:F")
            else:
                # Neither protected nor marked as coming from the folder. ReplaceFileW adds the entries of the folder to
                # such a list, which lets the other account in.
                set_security(path, "D:(A;;FA;;;SY)(A;;FA;;;BA)", DACL)
                self.assertTrue(sddl(path).endswith("D:(A;;FA;;;SY)(A;;FA;;;BA)"), sddl(path))
            self.assertEqual(self.other.code(path), DENIED)

        def watch_replacements(self, marked):
            """Replace restricted files many times while the other account tries to open them and what is written."""
            names = [f"restricted {number:02}" for number in range(24)]  # an archive takes up to 16 bytes
            for name in names:
                (self.out / name).write_bytes(OLD)
                self.restrict(self.out / name, marked)
            held_at = (names[0], names[len(names) // 2], names[-1])
            for name in held_at:
                self.add_pause_stream(self.out / name)  # a new file gets the streams of the old one
            before = {name: sddl(self.out / name) for name in names}
            # What makes the rest worth something: the account reaches the folder and reads there.
            opened = self.out / "open.bin"
            opened.write_bytes(OLD)
            with self.other.acting():
                self.assertEqual(opened.read_bytes(), OLD)
            # The Rust version holds an empty file of DIR open while it extracts, which everyone who reads DIR can see.
            def is_restricted(name):
                return name != "open.bin" and not name.endswith(".lock")

            with Watcher(self.other, self.out, is_restricted) as watcher:
                for round_number in range(3):
                    content = bytes([65 + round_number]) * (1 << 18)
                    for name in held_at:
                        self.assertEqual(self.other.code(f"{self.out / name}:pause"), DENIED)
                    pauses = [(name, self.pause(self.out / name)) for name in held_at]
                    process = self.start([(name, content) for name in names])
                    for name, held in pauses:
                        held.wait(process)
                        temporary = self.temporary_files()
                        self.assertEqual([path.stat().st_size for path in temporary], [len(content)])
                        # Every way to the new content and to the old one, while both are there.
                        short, short_of_temporary = short_name(self.out / name), short_name(temporary[0])
                        self.assertNotEqual(short.name, name, "no short name to try")
                        paths = (temporary[0], f"{temporary[0]}::$DATA", short_of_temporary, self.out / name,
                                 f"{self.out / name}::$DATA", short, f"{short}::$DATA")
                        self.assertEqual({str(path): self.other.code(path) for path in paths},
                                         {str(path): DENIED for path in paths})
                        # The other thread tries too while the tool is in the middle of this replacement.
                        tries = sum(count for (is_temporary, _), count in watcher.tried.items() if is_temporary)
                        watcher.look_again()
                        self.assertGreater(
                            sum(count for (is_temporary, _), count in watcher.tried.items() if is_temporary), tries)
                        held.release()
                    code, _, err = self.finish(process)
                    self.assertEqual(code, 0, err)
                    for name in names:
                        self.assertEqual((self.out / name).read_bytes(), content)
                        self.assertEqual(sddl(self.out / name), before[name])
                        self.assertEqual(self.other.code(self.out / name), DENIED)
            # A sharing violation would say that only that kept the account out. Not found is a name that is gone.
            self.assertLessEqual(watcher.codes(True), {DENIED, NOT_FOUND}, watcher.tried)
            self.assertLessEqual(watcher.codes(False), {DENIED, NOT_FOUND}, watcher.tried)
            self.assertIn(DENIED, watcher.codes(True), watcher.tried)
            self.assertIn(DENIED, watcher.codes(False), watcher.tried)
            self.assert_no_leftover()

        def test_other_account_never_opens_a_restricted_file_or_what_replaces_it(self):
            self.watch_replacements(marked=True)

        def test_other_account_never_opens_a_restricted_file_that_the_folder_would_open(self):
            self.watch_replacements(marked=False)

        def test_temporary_file_is_closed_from_its_creation(self):
            """The Python code in the test process, to try right after the call that creates the file."""
            self.file.write_bytes(OLD)
            self.restrict(self.file, marked=False)
            api = hsp.windows_api()
            tried = []

            def create(path, access, share, security, disposition, *rest):
                made = api.CreateFileW(path, access, share, security, disposition, *rest)
                if disposition == hsp.CREATE_NEW and path.endswith(".part") and made != hsp.INVALID_HANDLE:
                    tried.append(self.other.code(path))
                return made

            changed = type(api)(**{**vars(api), "CreateFileW": create})
            with mock.patch.object(hsp, "windows_api", lambda: changed):
                code, _, err = self.inside()
            self.assertEqual(code, 0, err)
            # A sharing violation would say that the access list of the file lets the account in.
            self.assertEqual(tried, [DENIED])

        def test_account_that_loses_access_while_the_file_is_written_never_opens_the_new_content(self):
            for how in ("a list of its own", "the entry of the account removed"):
                with self.subTest(how):
                    self.out = self.base / how
                    self.out.mkdir()
                    self.file = self.out / "b.bin"
                    self.file.write_bytes(OLD)
                    self.add_pause_stream(self.file)
                    with self.other.acting():
                        self.assertEqual(self.file.read_bytes(), OLD)
                    held = self.pause(self.file)
                    with Watcher(self.other, self.out, lambda name: name.endswith(".part")) as watcher:
                        process = self.start()
                        held.wait(process)
                        temporary, = self.temporary_files()
                        # The temporary file has the list of the old one, so only that nobody shares it is in the way.
                        self.assertEqual(self.other.code(temporary), SHARING_VIOLATION)
                        if how == "a list of its own":
                            self.restrict(self.file)
                        else:
                            self.command("icacls", str(self.file), "/inheritance:d")
                            self.command("icacls", str(self.file), "/remove", self.other.name)
                        self.assertEqual(self.other.code(self.file), DENIED)
                        watcher.look_again()
                        held.release()
                        result = self.finish(process)
                    self.assert_refused(result)
                    self.assertIn("the output changed", result[2])
                    self.assertNotIn(0, watcher.codes(True), watcher.tried)
                    self.assertEqual(self.file.read_bytes(), OLD)
                    self.assertEqual(self.other.code(self.file), DENIED)
                    self.assert_no_leftover()

        def test_access_that_is_taken_right_before_the_rename_is_taken_from_the_new_file(self):
            """The Python code in the test process, to act at the rename."""
            self.file.write_bytes(OLD)
            self.assertEqual(self.other.code(self.file), 0)
            api = hsp.windows_api()
            tried = []

            def rename(found, information, *args):
                if information != hsp.FILE_RENAME_INFO_EX:
                    return api.SetFileInformationByHandle(found, information, *args)
                self.restrict(self.file)
                done = api.SetFileInformationByHandle(found, information, *args)
                tried.append(self.other.code(self.file))  # before the new file is closed
                return done

            changed = type(api)(**{**vars(api), "SetFileInformationByHandle": rename})
            with mock.patch.object(hsp, "windows_api", lambda: changed):
                code, _, err = self.inside()
            self.assertEqual(code, 0, err)
            self.assertEqual(self.file.read_bytes(), NEW)
            self.assertNotIn(0, tried)
            self.assertEqual(len(tried), 1)
            self.assertEqual(self.other.code(self.file), DENIED)

        def test_handles_that_the_other_account_opened_before_reach_nothing_new(self):
            self.file.write_bytes(OLD)
            self.restrict(self.file)
            # The most that an account can hold without reading: asking about the file and waiting for it.
            self.command("icacls", str(self.file), "/grant", f"{self.other.name}:(RA,S)")
            with self.other.acting():
                self.assertEqual(open_code(self.file), DENIED)
                looking, code = open_handle(self.file, FILE_READ_ATTRIBUTES)
                self.assertEqual(code, 0)
                self.addCleanup(kernel32.CloseHandle, looking)
                listing, code = open_handle(self.out, FILE_LIST_DIRECTORY)
                self.assertEqual(code, 0)
                self.addCleanup(kernel32.CloseHandle, listing)
            code, _, err = self.finish(self.start())
            self.assertEqual(code, 0, err)
            with self.other.acting():
                self.assertEqual(read_handle(looking), DENIED)
                again = kernel32.ReOpenFile(looking, GENERIC_READ, 7, 0)
                self.assertEqual((again, ctypes.get_last_error()), (hsp.INVALID_HANDLE, DENIED))
                self.assertEqual(open_code(self.file), DENIED)
            size = ctypes.c_int64()
            check(kernel32.GetFileSizeEx(looking, ctypes.byref(size)))
            self.assertEqual(size.value, len(OLD), "the handle of before reaches another file")

        def test_file_that_another_account_holds_open_to_read_is_refused(self):
            self.file.write_bytes(OLD)
            with self.other.acting():
                reading, code = open_handle(self.file, GENERIC_READ)
            self.assertEqual(code, 0)
            self.addCleanup(kernel32.CloseHandle, reading)
            self.restrict(self.file)  # what the account opened before stays open
            before = metadata(self.file)
            result = self.finish(self.start())
            self.assert_refused(result)
            self.assertRegex(result[2], r"(WinError|os error) 32")  # as Python and as Rust tell it
            self.assertEqual(read_handle(reading), OLD)
            self.assertEqual(metadata(self.file), before)
            self.assert_no_leftover()

        def extract_as_other(self, files):
            """Run the tool as the other account, which gets a copy of it where it reads."""
            tool = shutil.copyfile(TOOL, self.base / "tool.py")
            arguments = [sys.executable, "-I", str(tool), "extract", self.write(program(files)), str(self.out)]
            return self.other.run(arguments, self.base)

        def test_account_without_privilege_does_not_take_the_file_of_another(self):
            self.command("icacls", str(self.out), "/grant", f"{self.other.name}:(OI)(CI)M")
            self.file.write_bytes(OLD)
            self.assertEqual(self.other.code(self.file, FILE_APPEND_DATA), 0, "the account can't write to the file")
            own = self.out / "own"
            with self.other.acting():
                own.write_bytes(OLD)
            before = metadata(self.file)
            result = self.extract_as_other([("own", NEW), ("b.bin", NEW)])
            self.assertEqual(result[0], 2, result)
            self.assertIn("b.bin: a new file can't keep the owner of the old one", result[2])
            # Its own file is replaced as ever.
            self.assertEqual(own.read_bytes(), NEW)
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assertEqual(metadata(self.file), before)
            self.assert_no_leftover()

        def file_of_another_owner(self, reader, name, denies, owner=LOCAL_SERVICE):
            """self.file, in a folder of its own, as one of owner that reader may read and the other account may not.
            With denies, its list also denies everyone the change of it. An owner of None leaves it to who runs the
            tests, with an entry for OWNER RIGHTS, without which that one could change the list all the same."""
            self.out = self.base / name
            self.out.mkdir()
            self.command("icacls", str(self.out), "/inheritance:r", "/grant:r",
                         f"{os.environ['USERNAME']}:(OI)(CI)F", "*S-1-5-32-544:(OI)(CI)F")
            self.file = self.out / "b.bin"
            self.file.write_bytes(OLD)
            self.add_pause_stream(self.file)
            # A list with entries of the folder, which a new file doesn't have before it is given the list.
            self.command("icacls", str(self.file), "/grant", f"{reader.name}:R")
            if denies:
                self.command("icacls", str(self.file), "/deny", "*S-1-1-0:(WDAC)")
            if owner is None:
                self.command("icacls", str(self.file), "/grant", "*S-1-3-4:F")
            else:
                self.command("icacls", str(self.file), "/setowner", f"*{owner}")
                self.assertIn("O:LS", sddl(self.file))
            self.assertEqual(reader.code(self.file), 0)
            self.assertEqual(self.other.code(self.file), DENIED)
            return metadata(self.file)

        def test_temporary_file_of_another_owner_is_closed_to_others_until_it_is_in_place(self):
            reader = Account("r")
            self.addCleanup(reader.remove)
            with restore_privilege():
                for name, denies in (("plain", False), ("denies its change", True)):
                    with self.subTest(name):
                        before = self.file_of_another_owner(reader, name, denies)
                        held = self.pause(self.file)
                        process = self.start()
                        held.wait(process)  # the new file has its content and the list of the old one
                        temporary, = self.temporary_files()
                        self.assertEqual(reader.code(temporary), SHARING_VIOLATION)
                        self.assertEqual(self.other.code(temporary), DENIED)
                        for account in (reader, self.other):
                            self.assertEqual(account.code(temporary, WRITE_DAC), DENIED)
                        held.release()
                        code, _, err = self.finish(process)
                        self.assertEqual(code, 0, err)
                        self.assertEqual(self.file.read_bytes(), NEW)
                        self.assertEqual(metadata(self.file), before)
                        self.assert_no_leftover()

        def test_temporary_file_of_another_owner_is_closed_to_others_from_each_creation_on(self):
            """The Python code in the test process, to try right after each call that creates a temporary file, at its
            first write and right before the rename."""
            reader = Account("r")
            self.addCleanup(reader.remove)
            api = hsp.windows_api()
            # Windows lets who has the privilege change the list of the file that it creates, so only without it a second
            # file is needed.
            for name, denies, owner, privilege, files in (
                    ("plain", False, LOCAL_SERVICE, restore_privilege, 1),
                    ("denies its change", True, LOCAL_SERVICE, restore_privilege, 1),
                    ("denies its change to who extracts", True, None, contextlib.nullcontext, 2)):
                with self.subTest(name), privilege():
                    before = self.file_of_another_owner(reader, name, denies, owner)
                    created, later = [], []

                    def look(path):
                        return (reader.code(path), self.other.code(path), reader.code(path, WRITE_DAC),
                                self.other.code(path, WRITE_DAC))

                    def create(path, access, share, security, disposition, *rest):
                        made = api.CreateFileW(path, access, share, security, disposition, *rest)
                        if security and path.endswith(".part") and made != hsp.INVALID_HANDLE:
                            created.append(look(path))
                        return made

                    def rename(found, information, *arguments):
                        if information == hsp.FILE_RENAME_INFO_EX:
                            later.append(look(next(self.out.glob(".hsp-unpack-*.part"))))
                        return api.SetFileInformationByHandle(found, information, *arguments)

                    def write():
                        later.append(look(next(self.out.glob(".hsp-unpack-*.part"))))

                    changed = type(api)(**{**vars(api), "CreateFileW": create,
                                           "SetFileInformationByHandle": rename})
                    with mock.patch.object(hsp, "windows_api", lambda: changed), \
                            self.before(hsp.os, "write", write):
                        code, _, err = self.inside()
                    self.assertEqual(code, 0, err)
                    self.assertEqual(metadata(self.file), before)
                    self.assertEqual(len(created), files)
                    for read_by_reader, read_by_other, *changed_by in created:
                        self.assertIn(read_by_reader, (SHARING_VIOLATION, DENIED))
                        self.assertIn(read_by_other, (SHARING_VIOLATION, DENIED))
                        self.assertEqual(changed_by, [DENIED, DENIED])
                    # With the list of the old one, only that the file is shared with nobody keeps the reader out.
                    self.assertEqual(later, [(SHARING_VIOLATION, DENIED, DENIED, DENIED)] * 2)

        def test_own_file_in_a_folder_that_keeps_owners_from_changing_lists_is_refused(self):
            """As on a share whose users get Modify and where an entry for OWNER RIGHTS gives no more to who creates a
            file. Windows takes no descriptor for a new file there. The other two let the owner change the list."""
            account = f"{self.other.name}:(OI)(CI)M"
            for name, change, is_replaced in (("owners", ("/grant", "*S-1-3-4:(OI)(CI)M"), False),
                                              ("owners with all", ("/grant", "*S-1-3-4:(OI)(CI)F"), True),
                                              ("denied", ("/deny", "*S-1-1-0:(OI)(CI)(WDAC)"), True)):
                with self.subTest(name):
                    self.out = self.base / name
                    self.out.mkdir()
                    self.file = self.out / "b.bin"
                    # The folder above has an entry for OWNER RIGHTS, which tempfile gives it.
                    self.command("icacls", str(self.out), "/inheritance:r", "/grant:r", account,
                                 f"{os.environ['USERNAME']}:(OI)(CI)F", "*S-1-5-32-544:(OI)(CI)F")
                    self.command("icacls", str(self.out), *change)
                    result = self.extract_as_other([("b.bin", OLD)])
                    self.assertEqual((result[0], self.file.read_bytes()), (0, OLD), result)
                    before = metadata(self.file)
                    result = self.extract_as_other([("b.bin", NEW)])
                    self.assertEqual(result[0], 0 if is_replaced else 2, result)
                    if not is_replaced:
                        self.assertIn("a new file with the owner and the access list of the old one", result[2])
                        self.assertIn("so the old one stays. Extract into another folder", result[2])
                    self.assertEqual(self.file.read_bytes(), NEW if is_replaced else OLD)
                    self.assertEqual(metadata(self.file), before)
                    self.assert_no_leftover()

        def file_without_read_access(self, stream=False):
            """self.file as one of the other account, which may write and delete it, and not read it."""
            self.command("icacls", str(self.out), "/grant", f"{self.other.name}:(OI)(CI)M")
            with self.other.acting():
                self.file.write_bytes(OLD)
            if stream:
                self.write_stream("kept", b"stream", self.file)
            self.command("icacls", str(self.file), "/inheritance:r", "/grant:r", "*S-1-5-32-544:F",
                         f"{self.other.name}:(W,D,RC,RA)")
            self.assertEqual(self.other.code(self.file), DENIED)
            self.assertEqual(self.other.code(self.file, FILE_APPEND_DATA), 0)
            return metadata(self.file)

        def test_file_that_the_account_may_write_but_not_read_is_replaced_and_stays_unreadable(self):
            before = self.file_without_read_access()
            result = self.extract_as_other([("b.bin", NEW)])
            self.assertEqual(result[0], 0, result)
            self.assertEqual(self.file.read_bytes(), NEW)
            self.assertEqual(metadata(self.file), before)
            self.assertEqual(self.other.code(self.file), DENIED)
            self.assert_no_leftover()

        def test_new_content_of_a_file_that_the_account_may_not_read_is_never_open_to_it(self):
            """The Python code in the test process, which acts as the other account, to try while it writes."""
            before = self.file_without_read_access()
            arguments = ["hsp-unpack", "extract", self.write(program([("b.bin", NEW)])), str(self.out)]
            tried = []

            def look():  # on the thread that already acts as the account
                tried.append(open_code(next(self.out.glob(".hsp-unpack-*.part"))))

            out, err = io.StringIO(), io.StringIO()
            with mock.patch.object(sys, "argv", arguments), contextlib.redirect_stdout(out), \
                    contextlib.redirect_stderr(err), self.before(hsp.os, "write", look), self.other.acting():
                code = hsp.main()
            self.assertEqual(code, 0, err.getvalue())
            self.assertEqual(tried, [DENIED])
            self.assertEqual(metadata(self.file), before)

        def test_stream_that_the_account_may_not_read_keeps_the_old_file(self):
            before = self.file_without_read_access(stream=True)
            result = self.extract_as_other([("b.bin", NEW)])
            self.assertEqual(result[0], 2, result)
            self.assertIn("keep the named streams of the old one", result[2])
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assertEqual(metadata(self.file), before)
            self.assert_no_leftover()

        def test_account_without_access_to_the_folder_keeps_the_file(self):
            for name in ("may not add files", "may not open it"):
                with self.subTest(name):
                    self.out = self.base / name
                    self.out.mkdir()
                    self.file = self.out / "b.bin"
                    self.file.write_bytes(OLD)
                    if name == "may not open it":
                        self.command("icacls", str(self.out), "/inheritance:r", "/grant:r",
                                     f"{os.environ['USERNAME']}:(OI)(CI)F")
                    else:
                        self.command("icacls", str(self.file), "/grant", f"{self.other.name}:M")
                        self.assertEqual(self.other.code(self.file, FILE_APPEND_DATA), 0)
                    before = metadata(self.file)
                    result = self.extract_as_other([("b.bin", NEW)])
                    self.assertEqual(result[0], 2, result)
                    self.assertIn("denied", result[2])
                    self.assertEqual(self.file.read_bytes(), OLD)
                    self.assertEqual(metadata(self.file), before)
                    self.assert_no_leftover()

        def interrupted(self, how):
            """Interrupt the tool while it replaces a restricted file and one that the other account reads."""
            for restricted in (True, False):
                with self.subTest(how, restricted=restricted):
                    self.out = self.base / f"restricted {restricted}"
                    self.out.mkdir()
                    self.file = self.out / "b.bin"
                    self.file.write_bytes(OLD)
                    if restricted:
                        self.restrict(self.file, marked=False)
                    self.add_pause_stream(self.file)
                    before = metadata(self.file)
                    held = self.pause(self.file)
                    if how == "Ctrl+C":
                        self.press_ctrl_c(held, restricted)
                    else:
                        options = {"creationflags": subprocess.CREATE_NEW_PROCESS_GROUP} if how == "Ctrl+Break" else {}
                        process = self.start(**options)
                        held.wait(process)
                        if how == "Ctrl+Break":
                            os.kill(process.pid, signal.CTRL_BREAK_EVENT)
                        else:
                            process.kill()  # TerminateProcess
                        status = process.wait(timeout=LIMIT)
                        self.assertEqual(status, 0xC000013A if how == "Ctrl+Break" else 1)
                        held.release()
                        left, = self.temporary_files()
                        # What is left has the whole new content and is read by who read the old file, and nobody else.
                        self.assertEqual(left.read_bytes(), NEW)
                        self.assertEqual(sddl(left), before[0])
                        self.assertEqual(self.other.code(left), DENIED if restricted else 0)
                        self.assertEqual(self.other.code(f"{left}::$DATA"), DENIED if restricted else 0)
                    self.assertEqual(self.file.read_bytes(), OLD)
                    self.assertEqual(metadata(self.file), before)
                    self.assertEqual(self.other.code(self.file), DENIED if restricted else 0)

        def press_ctrl_c(self, held, restricted):
            wrapper = self.base / "ctrl_c.py"
            wrapper.write_text(CTRL_C, encoding="utf-8")
            with socket.create_server(("127.0.0.1", 0)) as server:
                server.settimeout(LIMIT)
                command = [sys.executable, "-I", str(wrapper), str(server.getsockname()[1]), TOOL]
                process = self.start(command=command, stdin=subprocess.PIPE, creationflags=subprocess.CREATE_NO_WINDOW)
                delivered, _ = server.accept()
                with delivered:
                    delivered.settimeout(LIMIT)
                    held.wait(process)
                    process.stdin.write(b"c")
                    process.stdin.flush()
                    self.assertEqual(delivered.recv(1), bytes([signal.SIGINT]))
                    held.release()
                    code, _, err = self.finish(process)
            self.assertNotEqual(code, 0, err)
            self.assertIn("KeyboardInterrupt", err)
            self.assert_no_leftover()

        def test_killed_process_leaves_the_old_file_and_nothing_more_open(self):
            self.interrupted("TerminateProcess")

        def test_ctrl_break_leaves_the_old_file_and_nothing_more_open(self):
            self.interrupted("Ctrl+Break")

        def test_ctrl_c_leaves_the_old_file_and_no_temporary_one(self):
            self.interrupted("Ctrl+C")

        def test_full_disk_keeps_the_old_file(self):
            disk, mount = self.base / "disk.vhdx", self.base / "mount"
            mount.mkdir()

            def diskpart(*lines):
                script = self.base / "diskpart.txt"
                script.write_text("\n".join(lines) + "\n", encoding="ascii")
                self.command("diskpart", "/s", str(script))

            def detach():
                subprocess.run(["mountvol", str(mount), "/D"], capture_output=True, timeout=LIMIT)
                diskpart(f'select vdisk file="{disk}"', "detach vdisk")

            self.addCleanup(detach)
            diskpart(f'create vdisk file="{disk}" maximum=64 type=expandable', "attach vdisk",
                     "create partition primary", "format fs=ntfs quick", f'assign mount="{mount}"')
            self.out = mount / "out"
            self.out.mkdir()
            self.file = self.out / "b.bin"
            self.file.write_bytes(OLD)
            self.command("fsutil", "file", "createnew", str(mount / "filler"),
                         str(shutil.disk_usage(mount).free - (1 << 20)))
            before = metadata(self.file)
            result = self.finish(self.start([("b.bin", bytes(1 << 22))]))
            self.assert_refused(result)
            self.assertTrue("No space left" in result[2] or "WinError 112" in result[2], result[2])
            self.assertEqual(self.file.read_bytes(), OLD)
            self.assertEqual(metadata(self.file), before)
            self.assert_no_leftover()


if __name__ == "__main__":
    unittest.main()
