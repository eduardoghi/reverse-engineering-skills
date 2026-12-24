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
the classes of a multi-release JAR that Vineflower leaves out.
RealResultTest checks that the real Vineflower writes the methods that it can hide.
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
            with open(os.path.join(target, "A.java"), "w") as output:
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


PUBLIC_STATIC, SYNTHETIC, BRIDGE = 9, 0x1000, 0x40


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
                                "--only=p", sources=self.expected("p/q/A.java"))

        def test_an_earlier_output_survives_a_refusal(self):
            self.assert_sources(self.archive("in/app.jar", self.CLASS), sources=["p/A.java"])
            result = self.run_tool(self.archive("in/bad.jar", self.CLASS, ("../x", "", 0, b"")), "--clean")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertTrue(os.path.exists(os.path.join(self.output, "p", "A.java")))

        def expected(self, *names):
            """The stand-in names every source of a directory A.java, at the top."""
            return ["A.java"]

    if shutil.which("vineflower"):
        class RealVineflowerTest(HostileArchiveTest):
            real = True

            def expected(self, *names):
                return names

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
                    output.write('#!/bin/sh\nfor output; do :; done\necho "class A {}" > "$output/A.java"\n')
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
                                         "META-INF/versions//p/A.class", "x/META-INF/versions/9/p/A.class"), [])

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

    class KotlinSourcesTest(unittest.TestCase):
        def test_an_input_with_only_kotlin_classes(self):
            # Vineflower writes the classes that Kotlin compiled as .kt files.
            with tempfile.TemporaryDirectory() as folder:
                fake = os.path.join(folder, "bin", "vineflower")
                os.makedirs(os.path.dirname(fake))
                with open(fake, "w") as script:
                    script.write('#!/bin/sh\nfor last; do :; done\necho "class A" > "$last/A.kt"\n')
                os.chmod(fake, stat.S_IRWXU)
                archive = os.path.join(folder, "app.jar")
                with zipfile.ZipFile(archive, "w") as jar:
                    jar.writestr("A.class", "")
                env = dict(os.environ, PATH=os.path.dirname(fake) + os.pathsep + os.environ["PATH"], TMPDIR=folder)
                for options in ((), ("--only=p",)):
                    with self.subTest(options=options):
                        result = subprocess.run(["bash", TOOL, "--clean", *options, archive, os.path.join(folder, "out")],
                                                capture_output=True, text=True, env=env, timeout=60)
                        self.assertEqual(result.returncode, 0, result.stderr)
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
                    path = os.path.join(output, "p", "B.java")
                    if os.path.exists(path):
                        with open(path) as source:
                            return source.read()

            def test_a_method_that_runs_is_written_whatever_its_flags(self):
                for flag in (SYNTHETIC, BRIDGE, SYNTHETIC | BRIDGE):
                    with self.subTest(flag=hex(flag)):
                        data = class_with_method("p/B", b"\x10\x4d\xac", PUBLIC_STATIC | flag)  # bipush 77, ireturn
                        source = self.check({"p/B.class": data}, 0, "")
                        self.assertIn("return f();", source)
                        self.assertIn("return 77;", source)


if __name__ == "__main__":
    unittest.main()
