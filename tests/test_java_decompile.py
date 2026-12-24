"""Tests for bin/java-decompile, the bash wrapper around Vineflower.

A stand-in for Vineflower on PATH takes its place, so the tests run without it. The wrapper reads
the entry names of an archive with jar, so they need a JDK. They run on Linux only, since the
stand-ins are scripts.

OnlyTest checks what the wrapper asks Vineflower for. HostileArchiveTest checks that an archive with
entry names that would be written outside of the output is refused. Vineflower's --folder writes
every entry under the name it has there, ".." and absolute paths included, and its stand-in does the
same, reads the names from the central directory as Java does and, like the real one, opens a file
as an archive by its content. RealVineflowerTest runs the same archives through the real Vineflower
when it is installed. Every target is inside the temporary folder. VersionsTest checks the count of
the classes of a multi-release JAR that Vineflower leaves out. ResultTest checks the exit status and
what stderr says when the output is incomplete, wrong in places or leaves something of the input out,
from the comments and log lines that Vineflower 1.12.0 writes and from the classes that have no source.
RealResultTest checks the same with the real Vineflower, and that it writes the methods that it can
hide, or at least the rest of the class.
Run with `python3 -m unittest discover -s tests`.
"""
import binascii
import os
import re
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import unittest
import zipfile

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "java-decompile")

# Writes its arguments, one per line, and a source file in the output folder, its last argument.
VINEFLOWER = """#!/bin/sh
printf '%s\\n' "$@" > "$VINEFLOWER_ARGS"
for last; do :; done
mkdir -p "$last/com/foo" && echo 'class A {}' > "$last/com/foo/A.java"
"""

ARCHIVE_VINEFLOWER = """#!%s -I
import os, sys, zipfile
args = [a for a in sys.argv[1:] if not a.startswith("-")]
only = [a[7:] for a in sys.argv if a.startswith("--only=")]
source, target = args[-2:]
sources = [source] if os.path.isfile(source) else [
    os.path.join(folder, name) for folder, _, names in os.walk(source) for name in sorted(names)]
for path in sources:
    if not zipfile.is_zipfile(path):
        if path.endswith(".class"):
            path = os.path.join(target, os.path.relpath(path, source))[:-6] + ".java"
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w") as output:
                output.write("class A {}")
        continue
    with zipfile.ZipFile(path) as jar:
        names = {i.orig_filename: jar.read(i) for i in jar.infolist()}  # filename may come from the extra field
        if only and "--folder" in sys.argv and not any(n.startswith(only[0]) and n.endswith(".class") for n in names):
            sys.exit(1)  # the real one crashes here, and only with --folder
        files = {n[:-6] + ".java" if n.endswith(".class") else n: data for n, data in names.items()}
    if "--folder" in sys.argv:
        for name, data in files.items():
            name = os.path.join(target, name)
            os.makedirs(os.path.dirname(name), exist_ok=True)
            with open(name, "wb") as output:
                output.write(data)
    else:
        with zipfile.ZipFile(os.path.join(target, os.path.basename(path)), "w") as output:
            for name, data in files.items():
                output.writestr(name, data)
""" % sys.executable


def class_file(name):
    """The smallest class Vineflower reads: public class NAME extends Object, without members."""
    pool = b"".join(b"\x01" + struct.pack(">H", len(s)) + s for s in (name.encode(), b"java/lang/Object"))
    return (struct.pack(">IHHH", 0xCAFEBABE, 0, 52, 5) + pool + b"\x07\0\x01" + b"\x07\0\x02"
            + struct.pack(">7H", 0x21, 3, 4, 0, 0, 0, 0))


def class_with_method(name, code, flags):
    """public class NAME with a static method int f() of this code and flags, and int g(), which returns f()."""
    texts = (name.encode(), b"java/lang/Object", b"f", b"()I", b"Code", b"g")
    pool = b"".join(b"\x01" + struct.pack(">H", len(s)) + s for s in texts)
    pool += b"\x07\0\x01" + b"\x07\0\x02" + b"\x0c\0\x03\0\x04" + b"\x0a\0\x07\0\x09"  # two classes, f()I and NAME.f()I
    methods = b""
    for index, body, access in ((3, code, flags), (6, b"\xb8\0\x0a\xac", PUBLIC_STATIC)):  # invokestatic NAME.f(), ireturn
        methods += struct.pack(">4H", access, index, 4, 1) + struct.pack(">HIHHI", 5, len(body) + 12, 2, 0, len(body)) + body + bytes(4)
    return struct.pack(">IHHH", 0xCAFEBABE, 0, 49, 11) + pool + struct.pack(">6H", 0x21, 7, 8, 0, 0, 2) + methods + bytes(2)


def kotlin_class(name, flags):
    """A Kotlin class NAME with int g() and a method f() of these flags, whose type Function1<*, *> Vineflower can't write."""
    texts = (name.encode(), b"java/lang/Object", b"f", b"()Lkotlin/jvm/functions/Function1;", b"Code", b"g", b"()I",
             b"Signature", b"()Lkotlin/jvm/functions/Function1<**>;", b"RuntimeVisibleAnnotations", b"Lkotlin/Metadata;")
    pool = b"".join(b"\x01" + struct.pack(">H", len(s)) + s for s in texts) + b"\x07\0\x01" + b"\x07\0\x02"

    def method(access, index, descriptor, body, *attributes):
        code = struct.pack(">HIHHI", 5, len(body) + 12, 1, 1, len(body)) + body + bytes(4)
        return struct.pack(">4H", access, index, descriptor, 1 + len(attributes)) + code + b"".join(attributes)

    methods = method(flags, 3, 4, b"\x01\xb0", struct.pack(">HIH", 8, 2, 9))  # aconst_null, areturn
    methods += method(1, 6, 7, b"\x10\x4d\xac")  # bipush 77, ireturn
    return (struct.pack(">IHHH", 0xCAFEBABE, 0, 52, 14) + pool + struct.pack(">6H", 0x21, 12, 13, 0, 0, 2) + methods
            + struct.pack(">HHIHHH", 1, 10, 6, 1, 11, 0))


BROKEN_CODE = b"\x60\x60\x60\xac"  # iadd, iadd, iadd and ireturn, which Vineflower can't decompile with an empty stack
PUBLIC_STATIC, SYNTHETIC, BRIDGE = 9, 0x1000, 0x40


# Writes the tree of $SOURCES into the output folder, prints $LOG and, with $FAIL_ONLY, fails when it is given --only.
# When the wrapper asks for the lost classes again, it writes the tree of $AGAIN and runs $THEN.
RESULT_VINEFLOWER = """#!/bin/sh
for last; do :; done
for argument; do
    case $argument in
        --only=*) [ -z "$FAIL_ONLY" ] || exit 1 ;;
        "--included-classes=("*)
            printf '%s\\n' "$@" >"$AGAIN.args"
            cp -R "$AGAIN/." "$last/"
            echo "ERROR: printed twice" | tee /dev/stderr
            eval "$THEN"
            exit ;;
    esac
done
cp -R "$SOURCES/." "$last/"
cat "$LOG"
"""


def unicode_path(name, shown):
    """An Info-ZIP Unicode Path field, which makes unzip show another name for the entry."""
    data = struct.pack("<BI", 1, binascii.crc32(name.encode())) + shown.encode()
    return struct.pack("<HH", 0x7075, len(data)) + data


if sys.platform.startswith("linux"):
    class OnlyTest(unittest.TestCase):
        def setUp(self):
            self.tmp = tempfile.TemporaryDirectory()
            self.addCleanup(self.tmp.cleanup)
            folder = self.tmp.name
            fake = os.path.join(folder, "bin", "vineflower")
            os.makedirs(os.path.dirname(fake))
            with open(fake, "w") as output:
                output.write(VINEFLOWER)
            os.chmod(fake, os.stat(fake).st_mode | stat.S_IEXEC)
            self.jar = os.path.join(folder, "app.jar")
            with zipfile.ZipFile(self.jar, "w") as jar:
                jar.writestr("com/foo/A.class", b"\xca\xfe\xba\xbe")
                jar.writestr("com/foobar/B.class", b"\xca\xfe\xba\xbe")
            self.args = os.path.join(folder, "args.txt")
            self.env = dict(os.environ, PATH=os.path.dirname(fake) + os.pathsep + os.environ["PATH"],
                            VINEFLOWER_ARGS=self.args, TMPDIR=folder)

        def run_tool(self, *args):
            return subprocess.run(["bash", TOOL, *args], capture_output=True, text=True, env=self.env, timeout=60)

        def test_only_takes_a_package_and_not_every_name_that_starts_like_it(self):
            # Vineflower's --only matches the start of the path, so com/foo alone also takes com/foobar.
            for given in ("com/foo", "/com/foo/"):
                with self.subTest(given=given):
                    result = self.run_tool(f"--only={given}", self.jar, os.path.join(self.tmp.name, "out"), "--clean")
                    self.assertEqual(result.returncode, 0, result.stderr)
                    with open(self.args) as source:
                        self.assertIn("--only=com/foo/", source.read().splitlines())

        def test_hidden_members_are_asked_for_before_the_options_of_the_user(self):
            # The last value counts.
            asked = ["--remove-synthetic=false", "--remove-bridge=false"]
            for given in ([], ["--remove-synthetic=true"], ["--remove-bridge=true"]):
                with self.subTest(given=given):
                    result = self.run_tool("--clean", "--only=com/foo", self.jar, os.path.join(self.tmp.name, "out"), "--", *given)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    with open(self.args) as source:
                        found = [line for line in source.read().splitlines() if line.startswith("--remove-")]
                    self.assertEqual(found, asked + given)

    class HostileArchiveTest(unittest.TestCase):
        real = False

        def setUp(self):
            tmp = tempfile.TemporaryDirectory()
            self.addCleanup(tmp.cleanup)
            self.folder = tmp.name
            self.home = os.path.join(self.folder, "home")
            self.target = os.path.join(self.home, "profile")
            self.output = os.path.join(self.folder, "a", "out")
            for name in ("home", "a", "bin", "tmp"):
                os.mkdir(os.path.join(self.folder, name))
            with open(self.target, "w") as output:
                output.write("original")
            self.env = dict(os.environ, TMPDIR=os.path.join(self.folder, "tmp"))
            if not self.real:
                fake = os.path.join(self.folder, "bin", "vineflower")
                with open(fake, "w") as output:
                    output.write(ARCHIVE_VINEFLOWER)
                os.chmod(fake, stat.S_IRWXU)
                self.env["PATH"] = os.path.dirname(fake) + os.pathsep + os.environ["PATH"]

        def archive(self, path, *entries):
            """entries are (name, data, unix mode or 0, extra field)."""
            path = os.path.join(self.folder, path)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with zipfile.ZipFile(path, "w") as jar:
                for name, data, mode, extra in entries:
                    info = zipfile.ZipInfo(name)
                    info.create_system, info.external_attr, info.extra = 3, (mode or 0o100644) << 16, extra
                    jar.writestr(info, data)
            return path

        def run_tool(self, given, *options):
            result = subprocess.run(["bash", TOOL, *options, given, self.output], capture_output=True, text=True,
                                    env=self.env, timeout=60)
            self.assertEqual(os.listdir(self.home), ["profile"], result.stderr)
            with open(self.target) as source:
                self.assertEqual(source.read(), "original", result.stderr)
            return result

        def assert_refused(self, given, *options, archive=None):
            result = self.run_tool(given, *options)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn((archive or given) + " has entries that could be written outside", result.stderr)
            self.assertFalse(os.path.exists(self.output))

        def assert_sources(self, given, *options, sources):
            result = self.run_tool(given, *options)
            self.assertEqual(result.returncode, 0, result.stderr)
            found = [os.path.relpath(os.path.join(folder, name), self.output)
                     for folder, _, names in os.walk(self.output) for name in names if name.endswith(".java")]
            self.assertEqual(sorted(found), sorted(sources), result.stderr)
            return result

        CLASS = ("p/A.class", class_file("p/A"), 0, b"")

        def test_entry_names_that_leave_the_output(self):
            for name in ("../../home/profile", "p/../../../home/profile", self.target, "../../home/new.txt",
                         "../../home/new/", "a\n/../../../home/profile", "..\\..\\home\\profile", "C:/home/profile"):
                with self.subTest(name=name):
                    self.assert_refused(self.archive("in/app.jar", self.CLASS, (name, "changed", 0, b"")))

        def test_a_version_number_that_vineflower_drops(self):
            # Version -1 is how it marks an entry without a version, so it keeps only the rest, "/home/B.class".
            for version in ("-1", "-01"):
                with self.subTest(version=version):
                    name = "META-INF/versions/" + version + self.home + "/B.class"
                    self.assert_refused(self.archive("in/app.jar", self.CLASS, (name, class_file("B"), 0, b"")))

        def test_an_archive_in_a_subdirectory_that_the_root_lacks(self):
            # Vineflower would create /no-such-folder.
            archive = self.archive("in/no-such-folder/app.jar", self.CLASS)
            result = self.run_tool(os.path.join(self.folder, "in"))
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("would create /no-such-folder, outside of the output, for " + archive, result.stderr)
            self.assertFalse(os.path.exists(self.output))

        def test_a_long_list_of_names_is_checked_without_a_temporary_file(self):
            # A here-string of this size needs one, and bash that can't write it gives the status of a grep
            # that finds nothing, which would accept the archive. The limit keeps any file from being written.
            names = [("p/%05d/%s" % (index, "n" * 40), "", 0, b"") for index in range(3000)]
            archive = self.archive("in/app.jar", self.CLASS, *names, ("../../home/profile", "changed", 0, b""))
            self.env["JAVA_TOOL_OPTIONS"] = "-XX:-UsePerfData"
            result = subprocess.run(["bash", "-c", 'trap "" XFSZ; ulimit -f 0; exec bash "$0" "$@"', TOOL, archive,
                                     self.output], capture_output=True, text=True, env=self.env, timeout=60)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn(archive + " has entries that could be written outside", result.stderr)

        def test_dots_that_stay_inside_are_accepted(self):
            entries = [(name, "text", 0, b"") for name in ("..a", "p/b..", "p/...", "p/a..b/c.txt")]
            self.assert_sources(self.archive("in/app.jar", self.CLASS, *entries), sources=["p/A.java"])

        def test_a_class_entry_that_leaves_the_output(self):
            self.assert_refused(self.archive("in/app.jar", self.CLASS, ("../../home/B.class", class_file("B"), 0, b"")))

        def test_an_archive_is_recognized_by_its_content(self):
            for name in ("app.bin", "app", "app.jar.bak"):
                with self.subTest(name=name):
                    self.assert_refused(self.archive("in/" + name, self.CLASS, ("../../home/profile", "changed", 0, b"")))

        def test_a_name_that_unzip_shows_as_another(self):
            name = "../../home/profile"
            self.assert_refused(self.archive("in/app.jar", self.CLASS, (name, "changed", 0, unicode_path(name, "p/a.txt"))))

        def test_a_file_name_that_unzip_reads_as_a_pattern(self):
            self.archive("in/app1.jar", self.CLASS)
            self.assert_refused(self.archive("in/app[1].jar", self.CLASS, ("../../home/profile", "changed", 0, b"")))

        def test_an_archive_inside_a_directory(self):
            archive = self.archive("in/lib/app.jar", self.CLASS, ("../../home/profile", "changed", 0, b""))
            self.assert_refused(os.path.join(self.folder, "in"), archive=archive)
            os.mkdir(os.path.join(self.folder, "links"))
            link = os.path.join(self.folder, "links", "x.jar")
            os.symlink(archive, link)
            self.assert_refused(os.path.join(self.folder, "links"), archive=link)

        def test_a_find_that_does_not_run_is_an_error(self):
            # The find of Windows ends with 2 for these arguments.
            self.archive("in/app.jar", self.CLASS, ("../../home/profile", "changed", 0, b""))
            find = os.path.join(self.folder, "bin", "find")
            with open(find, "w") as output:
                output.write('#!/bin/sh\n[ "$1" != -L ] || exit 2\nPATH=${PATH#*:} exec find "$@"\n')
            os.chmod(find, stat.S_IRWXU)
            self.env["PATH"] = os.path.dirname(find) + os.pathsep + os.environ["PATH"]
            result = self.run_tool(os.path.join(self.folder, "in"))
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("find could not list the archives", result.stderr)
            self.assertFalse(os.path.exists(self.output))

        def test_a_link_in_the_archive_is_not_followed_by_the_only_fallback(self):
            # The classes are under BOOT-INF, so the entries are extracted and the two layouts merged. The
            # link of the first one has the name of a file of the second one.
            self.assert_sources(self.archive("in/app.jar", ("p/note.txt", self.target, stat.S_IFLNK | 0o777, b""),
                                             ("BOOT-INF/classes/p/note.txt", "changed", 0, b""),
                                             ("BOOT-INF/classes/p/q/A.class", class_file("p/q/A"), 0, b"")),
                                "--only=p", sources=["p/q/A.java"])

        def test_an_archive_that_the_only_fallback_extracts(self):
            inner = self.archive("x.jar", self.CLASS, ("../../home/profile", "changed", 0, b""))
            with open(inner, "rb") as source:
                entry = ("BOOT-INF/classes/p/x.jar", source.read(), 0, b"")
            given = self.archive("in/app.jar", ("BOOT-INF/classes/p/q/A.class", class_file("p/q/A"), 0, b""), entry)
            result = self.run_tool(given, "--only=p")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("outside of the output", result.stderr)

        def test_an_earlier_output_survives_a_refusal(self):
            self.assert_sources(self.archive("in/app.jar", self.CLASS), sources=["p/A.java"])
            result = self.run_tool(self.archive("in/bad.jar", self.CLASS, ("../x", "", 0, b"")), "--clean")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertTrue(os.path.exists(os.path.join(self.output, "p", "A.java")))

    if shutil.which("vineflower"):
        class RealVineflowerTest(HostileArchiveTest):
            real = True

            def test_names_outside_of_ascii(self):
                for locale in ("C.UTF-8", "C"):
                    for options in ((), ("--only=p",)):
                        with self.subTest(locale=locale, options=options):
                            self.output += "x"
                            self.env.update(LC_ALL=locale)
                            prefix = "BOOT-INF/classes/" if options else ""
                            names = ["p/\u00e9", "p/\u00fa"]
                            entries = [(prefix + name + ".class", class_file(name), 0, b"") for name in names]
                            self.assert_sources(self.archive("in/app.jar", *entries), *options, sources=[n + ".java" for n in names])

            def test_a_source_in_the_archive_does_not_replace_the_decompiled_class(self):
                for entries in ((("p/A.java", "decoy", 0, b""), self.CLASS), (self.CLASS, ("p/A.java", "decoy", 0, b""))):
                    with self.subTest(first=entries[0][0]):
                        self.output += "x"
                        self.assert_sources(self.archive("in/app.jar", *entries), sources=["p/A.java"])
                        with open(os.path.join(self.output, "p", "A.java")) as source:
                            self.assertIn("class A", source.read())

    class VersionsTest(unittest.TestCase):
        def warned(self, *names, only=None):
            with tempfile.TemporaryDirectory() as folder:
                fake = os.path.join(folder, "vineflower")
                with open(fake, "w") as output:
                    output.write('#!/bin/sh\nfor output; do :; done\nfor name in p x/META-INF/versions/9/p; do\n'
                                 'mkdir -p "$output/$name" && echo "class A {}" > "$output/$name/A.java"\ndone\n')
                os.chmod(fake, stat.S_IRWXU)
                with zipfile.ZipFile(os.path.join(folder, "app.jar"), "w") as jar:
                    for name in names:
                        jar.writestr(name, "")
                result = subprocess.run(
                    ["bash", TOOL, *(["--only=" + only] if only else []), os.path.join(folder, "app.jar"), os.path.join(folder, "out")],
                    capture_output=True, text=True, env=dict(os.environ, PATH=folder + os.pathsep + os.environ["PATH"]), timeout=60)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(len(result.stdout.splitlines()), 1)
                found = re.findall(r"warning: (\d+) classes under META-INF/versions", result.stderr)
                self.assertEqual(result.stderr == "", not found, result.stderr)
                return [int(count) for count in found]

        def test_classes_for_newer_versions_are_counted(self):
            self.assertEqual(self.warned("p/A.class", "META-INF/versions/9/p/A.class", "META-INF/versions/21/p/B.class"), [2])

        def test_other_entries_are_not(self):
            self.assertEqual(self.warned("p/A.class", "META-INF/versions/9/module-info.class", "META-INF/versions/9/p/a.txt",
                                         "x/META-INF/versions/9/p/A.class"), [])

        def test_the_names_of_a_jar_that_ends_its_lines_with_a_carriage_return(self):
            # As jar does on Windows.
            with tempfile.TemporaryDirectory() as folder:
                for tool, body in (("jar", "printf 'META-INF/versions/9/p/A.class\\r\\n'\n"),
                                   ("vineflower", 'for output; do :; done\necho "class A {}" > "$output/A.java"\n')):
                    path = os.path.join(folder, tool)
                    with open(path, "w") as output:
                        output.write("#!/bin/sh\n" + body)
                    os.chmod(path, stat.S_IRWXU)
                archive = os.path.join(folder, "app.jar")
                open(archive, "wb").close()
                result = subprocess.run(["bash", TOOL, archive, os.path.join(folder, "out")], capture_output=True, text=True,
                                        env=dict(os.environ, PATH=folder + os.pathsep + os.environ["PATH"]), timeout=60)
                self.assertIn("warning: 1 classes under META-INF/versions", result.stderr)

        def test_only_the_classes_under_the_prefix_count(self):
            names = ("p/A.class", "META-INF/versions/9/p/A.class", "META-INF/versions/9/pq/A.class",
                     "META-INF/versions/9/x/p/A.class", "META-INF/versions/9/a[b/A.class")
            self.assertEqual(self.warned(*names, only="p"), [1])
            self.assertEqual(self.warned(*names, only="a[b"), [1])
            self.assertEqual(self.warned(*names, only="q"), [])

    class ResultTest(unittest.TestCase):
        def setUp(self):
            tmp = tempfile.TemporaryDirectory()
            self.addCleanup(tmp.cleanup)
            self.folder = tmp.name
            fake = os.path.join(self.folder, "bin", "vineflower")
            os.makedirs(os.path.dirname(fake))
            with open(fake, "w") as output:
                output.write(RESULT_VINEFLOWER)
            os.chmod(fake, stat.S_IRWXU)
            self.output = os.path.join(self.folder, "out")
            self.env = dict(os.environ, PATH=os.path.dirname(fake) + os.pathsep + os.environ["PATH"], TMPDIR=self.folder,
                            SOURCES=os.path.join(self.folder, "sources"), LOG=os.path.join(self.folder, "log"),
                            AGAIN=os.path.join(self.folder, "again"), THEN="", FAIL_ONLY="", LC_ALL="C.UTF-8")

        def write(self, path, text=""):
            path = os.path.join(self.folder, path)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "wb") as output:
                output.write(text if isinstance(text, bytes) else text.encode())
            return path

        def jar(self, *entries):
            """entries are names, or (name, data)."""
            path = os.path.join(self.folder, "app.jar")
            with zipfile.ZipFile(path, "w") as jar:
                for entry in entries:
                    name, data = entry if isinstance(entry, tuple) else (entry, "")
                    jar.writestr(name, data)
            return path

        def run_tool(self, *options, given=None, sources=None, log="", extra=()):
            """Without sources, every class of the input that must have one does."""
            given = given or self.jar("p/A.class")
            if sources is None:
                if os.path.isdir(given):
                    names = [os.path.relpath(os.path.join(folder, name), given)
                             for folder, _, found in os.walk(given) for name in found]
                elif given.endswith(".class"):
                    names = [os.path.basename(given)]
                else:
                    with zipfile.ZipFile(given) as jar:
                        names = jar.namelist()
                sources = {name[:-6] + ".java": "class A {}\n" for name in names
                           if re.fullmatch(r"(?!META-INF/versions/\d)(.*/)?[^/$]*\.class", name)}
            for name, text in sources.items():
                self.write("sources/" + name, text)
            self.write("log", log)
            result = subprocess.run(["bash", TOOL, "--clean", *options, given, self.output, *extra], capture_output=True,
                                    text=True, env=self.env, timeout=60)
            shutil.rmtree(os.path.join(self.folder, "sources"))
            return result

        def assert_complete(self, result):
            self.assertEqual((result.returncode, result.stderr), (0, ""))

        def assert_line(self, result, status, *texts):
            """One line in stderr that has each of the texts, after the output was written."""
            self.assertEqual(result.returncode, status, result.stderr)
            self.assertEqual(len(result.stderr.splitlines()), 1, result.stderr)
            for text in texts:
                self.assertIn(text, result.stderr)
            self.assertIn(self.output + " (", result.stdout)

        def test_code_that_was_not_written_is_counted_and_the_first_file_named(self):
            method = "class %s {\n   void f() {\n      // $VF: Couldn't be decompiled\n   }\n}\n"
            result = self.run_tool(sources={"p/B.java": method % "B", "p/A.java": method % "A", "p/C.java": "class C {}\n"})
            self.assert_line(result, 1, "could not decompile: 2, such as " + os.path.join(self.output, "p", "A.java"))
            self.assertIn("javap", result.stderr)
            self.assertTrue(os.path.exists(os.path.join(self.output, "p", "C.java")))

        def test_every_comment_for_code_that_was_not_written(self):
            for name, text in (
                    ("A.java", "   Runnable r = () -> // $VF: Couldn't be decompiled;\n"),
                    ("A.java", "// $VF: Couldn't be decompiled\n// Please report this\n"),
                    ("A.java", "/* $VF: Couldn't be decompiled. Class p/A wasn't processed yet! */\n"),
                    ("A.java", "/*\n$VF: Unable to decompile class\nPlease report this\n*/\n"),
                    ("A.java", "$ VF: Unable to decompile class p/A\n"),
                    ("A.kt", "   return map(x, <unrepresentable>.INSTANCE)\n"),
                    ("A.kt", "   // $VF: Could not decompile lambda - root function was not found. Is this a suspend lambda?\n")):
                with self.subTest(text=text):
                    self.assert_line(self.run_tool(sources={"p/" + name: text}), 1, "could not decompile: 1,")

        def test_comments_that_say_the_code_is_wrong(self):
            for comment in ("Accidentally destroyed if statement, the decompiled code is not correct!",
                            "Variable merging failed for merge 3. Code has semantic differences!",
                            "One or more variable merging failures!", "Made invalid labels!", "Invalid label!",
                            "Irreducible bytecode has more than 5 nodes in sequence and was not entirely decomposed",
                            "Could not properly define all variable types!",
                            "Could not handle exception ranges with multiple entries",
                            "Couldn't set local class definition as local class statement was null",
                            "Variable merging added a var? 3", "Unable to simplify switch on enum",
                            "Could not create synchronized statement, marking monitor enters and exits",
                            "Could not fully resugar string concatentation!"):
                with self.subTest(comment=comment):
                    result = self.run_tool(sources={"p/A.java": "   // $VF: " + comment + "\n"})
                    self.assert_line(result, 1, "wrong or unfinished: 1, such as ")

        def test_comments_on_code_that_does_the_same_are_not_reported(self):
            comments = ("Could not inline inconsistent finally blocks",
                        "Unable to simplify switch-on-enum, as the enum class was not able to be found.",
                        "Could not verify finally blocks. A semaphore variable has been added to preserve control flow.",
                        "Could not resugar all assert statements!", "Removed empty exception range",
                        "Irreducible bytecode was duplicated to produce valid code", "Class flags could not be determined",
                        "synthetic method", "Please report this to the Vineflower issue tracker")
            text = "".join("   // $VF: %s\n" % comment for comment in comments)
            self.assert_complete(self.run_tool(sources={"p/A.java": text + "   /* $VF was: $$a */\n"}))

        def test_a_string_with_the_words_of_a_comment_is_not_one(self):
            text = ("""   String a = "// $VF: Couldn't be decompiled";\n"""
                    """   char q = '"'; String b = "// $VF: Made invalid labels!";\n"""
                    """   String b = "x \\" // $VF: Made invalid labels!";\n"""
                    """   String c = "\\\\"; String d = "$VF: Unable to decompile class <unrepresentable>.INSTANCE";\n""")
            self.assert_complete(self.run_tool(sources={"p/A.java": text}))

        def test_a_comment_after_a_string_counts(self):
            text = """   log("a \\" b", '"'); // $VF: Made invalid labels!\n"""
            self.assert_line(self.run_tool(sources={"p/A.java": text}), 1, "wrong or unfinished: 1,")

        LOST = "/*\n$VF: Unable to decompile class\nPlease report this\n*/\n"

        def run_with_lost(self, *options, again=None, names=("p/B",), **arguments):
            """Loses these classes the first time. again has the sources of the second, or nothing when it must not run."""
            shutil.rmtree(self.env["AGAIN"], ignore_errors=True)
            if os.path.exists(self.env["AGAIN"] + ".args"):
                os.remove(self.env["AGAIN"] + ".args")
            for name, text in (again or {}).items():
                self.write("again/" + name, text)
            self.log = "".join("ERROR: Class %s couldn't be fully decompiled.\n\tat x\n" % name for name in names)
            self.log += arguments.pop("log", "")
            sources = arguments.pop("sources", {"p/A.java": "class A {}\n", "p/B.kt": self.LOST})
            result = self.run_tool(*options, sources=sources, log=self.log, **arguments)
            self.assertNotIn("printed twice", result.stdout + result.stderr)
            self.assertEqual(os.path.exists(self.env["AGAIN"] + ".args"), again is not None)
            return result

        def read(self, *path):
            with open(os.path.join(self.folder, *path)) as source:
                return source.read()

        def test_a_lost_class_is_decompiled_again_without_the_hidden_members(self):
            given = self.jar("p/A.class", "p/B.class", "C.class")
            result = self.run_with_lost(given=given, names=("p/B", "C"), extra=("--", "--banner=x"),
                                        sources={"p/A.java": "class A {}\n", "p/B.kt": self.LOST, "C.java": self.LOST},
                                        again={"p/B.kt": "class B\n", "C.java": "class C {}\n"})
            self.assert_line(result, 1, "decompiled again without their members with the synthetic or bridge flag: 2, such as "
                             + os.path.join(self.output, "C.java"), "javap")
            self.assertEqual(result.stdout.count(self.log), 1)
            self.assertEqual((self.read("out", "p", "B.kt"), self.read("out", "C.java")), ("class B\n", "class C {}\n"))
            args = self.read("again.args").splitlines()
            self.assertIn("--included-classes=(\\Qp/B\\E|\\QC\\E)([$].*)?", args)
            for option in ("--remove-synthetic", "--remove-bridge"):
                self.assertEqual([value for value in args if value.startswith(option)], [option + "=false", option + "=true"])
            self.assertEqual(args[-3:-1], ["--banner=x", given])

        def test_only_a_lost_source_is_replaced_and_only_by_one_that_is_not(self):
            sources = {"p/A.java": "class A { int all; }\n", "p/B.kt": self.LOST, "p/C.java": self.LOST}
            method = "class C {\n   // $VF: Couldn't be decompiled\n}\n"
            result = self.run_with_lost(sources=sources, names=("p/B", "p/C"), given=self.jar("p/A.class", "p/B.class", "p/C.class"),
                                        again={"p/A.java": "class A {}\n", "p/B.kt": self.LOST, "p/C.java": method})
            self.assertEqual(result.returncode, 1)
            lost, recovered = result.stderr.splitlines()
            self.assertIn("could not decompile: 2, such as " + os.path.join(self.output, "p", "B.kt"), lost)
            self.assertIn("without their members with the synthetic or bridge flag: 1, such as "
                          + os.path.join(self.output, "p", "C.java"), recovered)
            self.assertEqual(self.read("out", "p", "A.java"), sources["p/A.java"])
            self.assertEqual(self.read("out", "p", "C.java"), method)

        def test_when_the_lost_classes_are_not_decompiled_again(self):
            for option in ("--remove-synthetic=true", "--remove-bridge=false", "-rsy=1", "-rbr=1", "--only=p/B",
                           "--included-classes=p/B", "--rename-members", "-ren=1", "-cfg=x"):
                with self.subTest(option=option):
                    self.assert_line(self.run_with_lost(extra=("--", option)), 1, "could not decompile: 1,")
            self.assert_line(self.run_with_lost(names=()), 1, "could not decompile: 1,")

        def test_a_second_run_that_fails_changes_nothing(self):
            self.env["THEN"] = "exit 3"
            self.assert_line(self.run_with_lost(again={"p/B.kt": "class B\n"}), 1, "could not decompile: 1,")
            self.assertEqual(self.read("out", "p", "B.kt"), self.LOST)

        def test_the_first_log_is_the_one_that_is_checked(self):
            result = self.run_with_lost(again={"p/B.kt": "class B\n"}, log="ERROR: Skipping writing already existing class: p/A\n")
            self.assertIn("decompiled again", result.stderr.splitlines()[0])
            self.assertIn("from one copy only: 1, such as p/A.", result.stderr.splitlines()[1])

        def test_lost_classes_among_the_ones_that_only_extracts(self):
            self.env["FAIL_ONLY"] = "1"
            result = self.run_with_lost("--only=p", given=self.jar("BOOT-INF/classes/p/A.class", "BOOT-INF/classes/p/B.class"),
                                        again={"p/B.kt": "class B\n"})
            self.assertIn("decompiled again", result.stderr)
            self.assertRegex(self.read("again.args").splitlines()[-2], r"/java-decompile\.[^/]*/classes$")

        def test_a_name_that_ends_the_quotes_is_not_asked_for(self):
            for name in ("p/C\\E(a|a?)+\\1b\\Q", "p/C\\\\E"):
                with self.subTest(name=name):
                    self.run_with_lost(names=(name, "p/B"), again={"p/B.kt": "class B\n"})
                    self.assertIn("--included-classes=(\\Qp/B\\E)([$].*)?", self.read("again.args").splitlines())
            self.run_with_lost(names=(name,))

        def test_a_source_with_a_line_break_in_its_name(self):
            """The second line of the name is a path to a file of the user, seen from the current folder."""
            self.addCleanup(os.chdir, os.getcwd())
            os.chdir(self.folder)
            self.write("src/Main.kt", "of the user\n")
            result = self.run_with_lost(sources={"src/Main.kt": self.LOST, "z/B\nsrc/Main.kt": self.LOST}, names=("src/Main",),
                                        again={"src/Main.kt": self.LOST, "z/B\nsrc/Main.kt": "class B\n"})
            self.assertEqual(result.returncode, 1)
            self.assertNotIn("cannot open", result.stderr)
            self.assertEqual(self.read("src", "Main.kt"), "of the user\n")
            self.assertEqual(self.read("out", "src", "Main.kt"), self.LOST)
            self.assertEqual(self.read("out", "z", "B\nsrc", "Main.kt"), "class B\n")

        def test_too_many_lost_classes_for_a_command_line(self):
            names = ["p/B%d" % number for number in range(4000)]
            self.run_with_lost(names=names, again={"p/B.kt": "class B\n"})
            self.assertIn("--included-classes=(.*)([$].*)?", self.read("again.args").splitlines())

        def test_a_signal_while_the_lost_classes_are_decompiled_again(self):
            self.env["THEN"] = 'kill -TERM "$PPID"; exec sleep 60'
            result = self.run_with_lost(again={"p/B.kt": "class B\n"})
            self.assertEqual(result.returncode, 143)
            self.assertIn("terminated, %s may be incomplete" % self.output, result.stderr)
            self.assertEqual([name for name in os.listdir(self.folder) if name.startswith("java-decompile.")], [])

        def test_a_class_that_is_in_the_input_twice(self):
            log = "".join("ERROR: Skipping %s already existing class: p/%s\n" % (step, name)
                          for name in "AB" for step in ("processing", "writing"))
            result = self.run_tool(log=log)
            self.assert_line(result, 1, "decompiled from one copy only: 2, such as p/A.")
            self.assertIn(log, result.stdout)
            # The copy under another folder has no source of its own, and --only=p leaves q/A out.
            given = self.jar("p/A.class", "BOOT-INF/classes/p/A.class")
            log = "ERROR: Skipping writing already existing class: %s/A\n"
            result = self.run_tool(given=given, sources={"p/A.java": ""}, log=log % "p")
            self.assert_line(result, 1, "decompiled from one copy only: 1, such as p/A.")
            self.assert_complete(self.run_tool("--only=p", log=log % "q"))

        def test_other_errors_of_the_log(self):
            self.assert_line(self.run_tool(log="ERROR: Cannot write class file x\njava.io.IOException\n\tat x\n"), 1,
                             "errors that Vineflower printed above", ": 1, such as ERROR: Cannot write class file x")
            self.assert_line(self.run_tool(log="warn: missing 'x', ignored\n"), 1, ": 1, such as warn: missing 'x'")
            self.assert_complete(self.run_tool(extra=("--", "--log-level=warn"), log="WARN:  Mismatched field signature\n"))

        def test_the_errors_behind_a_comment_are_not_reported_twice(self):
            result = self.run_tool(sources={"p/A.java": "// $VF: Couldn't be decompiled\n"},
                                   log="ERROR: Class p/A couldn't be fully decompiled.\n")
            self.assert_line(result, 1, "could not decompile: 1,")

        def test_archives_inside_the_input_are_counted_once(self):
            given = self.jar("p/A.class", "BOOT-INF/lib/x.jar", "WEB-INF/lib/y.JAR", "z.war", "data.zip", "dir.jar/")
            self.assert_line(self.run_tool(given=given), 0, "not decompiled: 3, such as BOOT-INF/lib/x.jar.")

        def test_archives_inside_a_directory_input(self):
            # Vineflower opens the .jar and .zip files of a directory, and what is inside them is copied.
            self.write("in/a/x.war")
            self.write("in/c.ZIP")
            with zipfile.ZipFile(self.write("in/b.jar"), "w") as jar:
                jar.writestr("lib/y.jar", "")
            result = self.run_tool(given=os.path.join(self.folder, "in"), sources={"p/A.java": ""})
            self.assert_line(result, 0, "not decompiled: 3,")

        def test_classes_for_newer_versions_in_several_archives(self):
            for name in ("a.jar", "b.jar"):
                with zipfile.ZipFile(self.write("in/" + name), "w") as jar:
                    jar.writestr("META-INF/versions/9/p/A.class", "")
                    jar.writestr("META-INF/versions/9/p/B.class", "")
            result = self.run_tool(given=os.path.join(self.folder, "in"), sources={"p/A.java": ""})
            self.assert_line(result, 0, "warning: 4 classes under META-INF/versions in 2 archives such as ")

        def test_a_class_without_a_source(self):
            result = self.run_tool(given=self.jar("p/A.class", "p/B.class", "p/q/C.class", "p/A$1.class", "p/B.txt"),
                                   sources={"p/A.java": "", "B.java": "", "p/q/C.kt": ""})
            self.assert_line(result, 1, "no source in the output: 1, such as p/B.class.")
            for name in ("p/A.class", "a.jar"):
                self.write("in/" + name)
            with zipfile.ZipFile(os.path.join(self.folder, "in", "a.jar"), "w") as jar:
                jar.writestr("p/B.class", "")
            result = self.run_tool(given=os.path.join(self.folder, "in"), sources={"p/C.java": ""})
            self.assert_line(result, 1, "no source in the output: 2, such as p/A.class.")

        def test_classes_that_have_their_source_under_the_name_of_the_entry(self):
            for name in ("module-info", "p/package-info", "BOOT-INF/classes/p/A", "META-INF/versions/x/p/A", "a$b/C",
                         "p/\u00e9"):
                with self.subTest(name=name):
                    given = self.jar(name + ".class")
                    self.assert_complete(self.run_tool(given=given))
                    self.assert_line(self.run_tool(given=given, sources={"p/X.java": ""}), 1, "no source in the output: 1,")

            # jar writes another character for a letter that the locale lacks.
            self.assert_complete(self.run_tool(given=self.jar("p/?.class"), sources={"p/\u00e9.java": ""}))

        def test_the_versions_of_a_directory_are_decompiled(self):
            # Unlike the ones of a JAR.
            name = "META-INF/versions/9/p/A"
            self.write("in/" + name + ".class")
            for source, status in ((name, 0), ("p/A", 1)):
                with self.subTest(source=source):
                    result = self.run_tool(given=os.path.join(self.folder, "in"), sources={source + ".java": ""})
                    self.assertEqual((result.returncode, len(result.stderr.splitlines())), (status, status), result.stderr)

        def test_a_class_with_a_slash_after_its_name(self):
            # Java loads it, and Vineflower takes it for a folder. A source in the archive doesn't stand for it.
            for name in ("p/B.class/", "p/A$1.class/"):
                with self.subTest(name=name):
                    result = self.run_tool(given=self.jar("p/A.class", (name, "code")), sources={"p/A.java": "", "p/B.java": ""})
                    self.assert_line(result, 1, "no source in the output: 1, such as %s. Extract" % name)

        def test_options_that_choose_or_rename_classes(self):
            given = self.jar("p/A.class", "p/B.class")
            for option in ("--included-classes=p/A", "--excluded-classes=p/B", "--only=p/A", "--rename-members", "-ren=1"):
                with self.subTest(option=option):
                    self.assert_complete(self.run_tool(given=given, sources={"p/A.java": ""}, extra=("--", option)))
            self.assertEqual(self.run_tool(given=given, sources={"p/A.java": ""}, extra=("--", "--banner=x")).returncode, 1)

        def test_only_asks_for_the_classes_under_the_prefix(self):
            given = self.jar("p/A.class", "BOOT-INF/classes/p/B.class", "pq/C.class", "BOOT-INF/classes/pq/D.class")
            sources = {"p/A.java": "", "BOOT-INF/classes/p/B.java": ""}
            self.assert_complete(self.run_tool("--only=p", given=given, sources=sources))
            del sources["BOOT-INF/classes/p/B.java"]
            self.assert_line(self.run_tool("--only=p", given=given, sources=sources), 1,
                             "no source in the output: 1, such as BOOT-INF/classes/p/B.class.")

        def test_layouts_that_only_merges(self):
            self.env["FAIL_ONLY"] = "1"  # so that the entries are extracted and merged
            layouts = ("BOOT-INF/classes/p/A.class", "WEB-INF/classes/p/B.class")
            for names, sources, text in ((layouts, "AB", None), (layouts, "A", "no source in the output: 1, such as p/B.class."),
                                         ((*layouts, "p/A.class"), "AB", "from one copy only: 1, such as p/A.")):
                with self.subTest(names=names, sources=sources):
                    result = self.run_tool("--only=p", given=self.jar(*names), sources={"p/%s.java" % n: "" for n in sources})
                    lines = result.stderr.splitlines()
                    self.assertIn("extracting matching entries", lines[0])
                    self.assertEqual((result.returncode, len(lines)), (1, 2) if text else (0, 1), result.stderr)
                    self.assertIn(text or "", lines[-1])

        def test_inner_classes_next_to_a_class_file(self):
            for name in ("in/A.class", "in/A$1.class", "in/A$B.class", "in/AB$1.class", "in/C.class"):
                self.write(name)
            result = self.run_tool(given=os.path.join(self.folder, "in", "A.class"))
            self.assert_line(result, 0, "their code is missing: 2.")
            self.assert_complete(self.run_tool(given=os.path.join(self.folder, "in", "C.class")))

        def test_names_that_differ_only_in_case(self):
            given = self.jar("p/a.class", "p/A.class", "P/b.class", "p/b$C.class", "p/b$c.class")
            self.assert_complete(self.run_tool(given=given))
            # What a file system that ignores case keeps.
            result = self.run_tool(given=given, sources={"p/A.java": "", "p/b.java": ""})
            self.assert_line(result, 1, "no source in the output: 1, such as p/")

        def test_a_name_with_characters_that_a_terminal_acts_on_is_quoted(self):
            result = self.run_tool(given=self.jar("p/A.class", "p/\x1b[2J.war"))
            self.assert_line(result, 0, "p/\\E[2J.war")

        def test_kotlin_sources_count(self):
            for options in ((), ("--only=p",)):
                with self.subTest(options=options):
                    result = self.run_tool(*options, sources={"p/A.kt": "class A\n"})
                    self.assert_complete(result)
                    self.assertIn("(1 files)", result.stdout)

    if shutil.which("vineflower"):
        class RealResultTest(unittest.TestCase):
            def check(self, entries, status, text):
                """Runs with and without --only, and returns the source of p/B.class."""
                with tempfile.TemporaryDirectory() as folder:
                    archive, output = os.path.join(folder, "app.jar"), os.path.join(folder, "out")
                    with zipfile.ZipFile(archive, "w") as jar:
                        for name, data in {"p/A.class": class_file("p/A"), **entries}.items():
                            jar.writestr(name, data)
                    for options in ((), ("--only=p",)):
                        with self.subTest(options=options):
                            result = subprocess.run(["bash", TOOL, "--clean", *options, archive, output],
                                                    capture_output=True, text=True, env=dict(os.environ, TMPDIR=folder),
                                                    timeout=60)
                            self.assertEqual(result.returncode, status, result.stderr)
                            self.assertIn(text.replace("OUTPUT", output), result.stderr)
                            self.assertTrue(os.path.exists(os.path.join(output, "p", "A.java")))
                    for path in (os.path.join(output, "p", "B.java"), os.path.join(output, "p", "B.kt")):
                        if os.path.exists(path):
                            with open(path) as source:
                                return source.read()

            def test_a_method_that_vineflower_cannot_decompile(self):
                self.check({"p/B.class": class_with_method("p/B", BROKEN_CODE, PUBLIC_STATIC)}, 1,
                           "could not decompile: 1, such as OUTPUT/p/B.java")

            def test_a_method_that_runs_is_written_whatever_its_flags(self):
                for flag in (SYNTHETIC, BRIDGE, SYNTHETIC | BRIDGE):
                    with self.subTest(flag=hex(flag)):
                        data = class_with_method("p/B", b"\x10\x4d\xac", PUBLIC_STATIC | flag)  # bipush 77, ireturn
                        source = self.check({"p/B.class": data}, 0, "")
                        self.assertIn("return f();", source)
                        self.assertIn("return 77;", source)

            def test_a_kotlin_class_that_is_lost_with_a_hidden_method(self):
                for flag in (SYNTHETIC, BRIDGE):
                    with self.subTest(flag=hex(flag)):
                        source = self.check({"p/B.class": kotlin_class("p/B", 1 | flag)}, 1,
                                            "synthetic or bridge flag: 1, such as OUTPUT/p/B.kt.")
                        self.assertIn("77", source)
                self.assertIn("Unable to decompile class", self.check({"p/B.class": kotlin_class("p/B", 1)}, 1,
                                                                      "could not decompile: 1, such as OUTPUT/p/B.kt"))

            def test_a_class_with_a_slash_after_its_name(self):
                self.assertIsNone(self.check({"p/B.class/": class_file("p/B")}, 1, "no source in the output: 1, such as p/B.class"))


if __name__ == "__main__":
    unittest.main()
