"""Tests for bin/gem-log.c, which only builds and runs on Linux.

The library is compiled here and preloaded in front of a stand-in for the kernel, another
preloaded library whose ioctl succeeds and rounds the size up, so no GPU is needed. Run with
`python3 -m unittest discover -s tests`. Needs gcc and the DRM headers of the kernel.
"""
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

if sys.platform.startswith("linux"):
    import resource

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
SOURCE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "gem-log.c")

KERNEL = r"""
#include <drm/i915_drm.h>
#include <stdarg.h>
// Every request succeeds, and a buffer gets the size rounded up to a page, as i915 does.
int ioctl(int fd, unsigned long req, ...) {
    va_list ap;
    va_start(ap, req);
    struct drm_i915_gem_create *c = va_arg(ap, void *);
    va_end(ap);
    if (req == DRM_IOCTL_I915_GEM_CREATE || req == DRM_IOCTL_I915_GEM_CREATE_EXT)
        c->size = (c->size + 4095) & ~4095ULL;
    return 0;
}
"""

PROGRAM = r"""
#include <drm/i915_drm.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
static volatile int left = -1; // How many times malloc works before it fails once
void *__libc_malloc(size_t);
void *malloc(size_t size) {
    if (left < 0 || left--) return __libc_malloc(size);
    errno = ENOMEM;
    return NULL;
}
__attribute__((noinline)) static int create(int depth) {
    struct drm_i915_gem_create old = {.size = 524288};
    return depth ? create(depth - 1) + 1 : ioctl(3, DRM_IOCTL_I915_GEM_CREATE, &old);
}
static void *many(void *unused) {
    for (int i = 0; i < 500; i++) create(0);
    return unused;
}
int main(int argc, char **argv) {
    struct drm_i915_gem_create_ext new = {.size = 5000};
    struct drm_gem_close gone = {0};
    struct rlimit files, none;
    const char *mode = argc > 1 ? argv[1] : "";
    getrlimit(RLIMIT_NOFILE, &files);
    if (!strcmp(mode, "files")) {
        none = files;
        none.rlim_cur = 3;
        setrlimit(RLIMIT_NOFILE, &none);
        create(0);
        setrlimit(RLIMIT_NOFILE, &files);
    }
    if (!strcmp(mode, "threads")) {
        pthread_t threads[8];
        for (int i = 0; i < 8; i++) pthread_create(&threads[i], 0, many, 0);
        for (int i = 0; i < 8; i++) pthread_join(threads[i], 0);
    }
    create(atoi(mode));
    if (!strcmp(mode, "fork") && !fork()) return create(0);
    wait(0);
    if (!strcmp(mode, "replace") || !strcmp(mode, "close"))
        for (int fd = 3; fd < 64; fd++) close(fd);
    if (!strcmp(mode, "replace"))
        for (int fd = 3; fd < 64; fd++) open(argv[2], O_WRONLY | O_CREAT, 0600);
    if (!strcmp(mode, "close") && (create(0) || fcntl(3, F_GETFD) < 0)) return 2; // The log had the first number
    if (!strcmp(mode, "memory")) {
        left = atoi(argv[2]);
        create(0);
    }
    int next = dup(0);
    close(next);
    errno = 1234;
    ioctl(3, DRM_IOCTL_I915_GEM_CREATE_EXT, &new);
    ioctl(3, DRM_IOCTL_GEM_CLOSE, &gone);
    return errno != 1234 || dup(0) != next; // Which the program would see
}
"""

if sys.platform.startswith("linux"):
    class GemLogTest(unittest.TestCase):
        @classmethod
        def setUpClass(cls):
            cls.tmp = tempfile.TemporaryDirectory()
            folder = cls.tmp.name
            for name, text in (("kernel.c", KERNEL), ("program.c", PROGRAM)):
                with open(os.path.join(folder, name), "w") as output:
                    output.write(text)
            cls.library = os.path.join(folder, "gem-log.so")
            cls.kernel = os.path.join(folder, "kernel.so")
            cls.program = os.path.join(folder, "program")
            for command in (["gcc", "-shared", "-fPIC", "-O1", "-pthread", "-o", cls.library, SOURCE, "-ldl"],
                            ["gcc", "-shared", "-fPIC", "-O1", "-o", cls.kernel, os.path.join(folder, "kernel.c")],
                            ["gcc", "-O1", "-pthread", "-o", cls.program, os.path.join(folder, "program.c")]):
                subprocess.run(command, check=True, capture_output=True)

        @classmethod
        def tearDownClass(cls):
            cls.tmp.cleanup()

        def run_program(self, *command, gemlog="gem.txt", **options):
            """Run a command, the program by default. Returns the records of each log, by name, and what was said."""
            self.folder = tempfile.mkdtemp(dir=self.tmp.name)
            env = {**os.environ, "LD_PRELOAD": f"{self.library} {self.kernel}", "GEMLOG": gemlog}
            if gemlog is None:
                del env["GEMLOG"]
            options = {"stderr": subprocess.PIPE, "cwd": self.folder, **options}
            done = subprocess.run(command or [self.program], env=env, check=True, timeout=60, text=True, **options)
            return {log.name: log.read_text().split("#GEM ")[1:] for log in pathlib.Path(self.folder).iterdir()}, done.stderr

        def sizes(self, logs):
            return sorted([record.split()[1] for record in records] for records in logs.values())

        def test_buffers_of_both_create_requests_are_logged(self):
            logs, said = self.run_program()
            # The size the kernel gave back, the older request first, and nothing for GEM_CLOSE.
            self.assertEqual((self.sizes(logs), said), ([["524288", "8192"]], ""))
            self.assertRegex(*logs, r"^gem\.txt\.\d+$")

        def test_each_program_has_a_log(self):
            logs, said = self.run_program("sh", "-c", '"$0"; "$0" fork', self.program)
            self.assertEqual((self.sizes(logs), said), ([["524288", "524288", "8192"], ["524288", "8192"]], ""))

        def test_an_earlier_log_stays(self):
            logs, said = self.run_program("sh", "-c", 'echo "#GEM 1 77 before" > gem.txt.$$; exec "$0"', self.program)
            self.assertEqual((self.sizes(logs), said), ([["524288", "8192"], ["77"]], ""))
            self.assertRegex(max(logs), r"^gem\.txt\.\d+\.1$")

        def test_threads_write_whole_records_to_one_log(self):
            logs, said = self.run_program(self.program, "threads")
            self.assertEqual((self.sizes(logs), said), ([["524288"] * 4001 + ["8192"]], ""))
            stacks = [record.split("\n", 1)[1] for record in list(logs.values())[0]]
            self.assertEqual(set(stacks[:4000]), {stacks[0]})

        def test_a_file_that_took_the_descriptor_of_the_log_is_left_alone(self):
            logs, said = self.run_program(self.program, "replace", "data")
            self.assertEqual((logs.pop("data"), self.sizes(logs), said), ([], [["524288", "8192"]], ""))
            self.assertEqual(os.path.getsize(os.path.join(self.folder, "data")), 0)

        def test_a_log_that_got_its_descriptor_back_stays_open(self):
            # Closing it would take it from the threads that found it open.
            logs, said = self.run_program(self.program, "close")
            self.assertEqual((self.sizes(logs), said), ([["524288", "524288", "8192"]], ""))

        def test_a_stack_that_was_cut_ends_in_dots(self):
            def stack(depth):
                return list(self.run_program(self.program, str(depth))[0].values())[0][0].splitlines()[1:]

            fits = 64 - len(stack(0))
            for depth, length, dots in (fits, 64, []), (fits + 1, 65, [64]), (200, 65, [64]):
                with self.subTest(depth):
                    lines = stack(depth)
                    self.assertEqual((len(lines), [n for n, line in enumerate(lines) if line == "..."]), (length, dots))

        def test_what_the_log_lacks_is_said_once(self):
            unnamed, long = "GEMLOG doesn't name a file", self.tmp.name.ljust(4090, "/") + "gem"
            for name, why in ((None, unnamed), ("", unnamed), ("./", unnamed), ("/dev/null/gem.txt", "Not a directory"),
                              (long, "File name too long")):
                with self.subTest(name):
                    logs, said = self.run_program(self.program, "fork", gemlog=name)
                    self.assertEqual(logs, {})
                    self.assertRegex(said, rf"^gem-log: the log lacks buffers of process \d+: {why}\n$")

        def test_no_descriptor_for_the_log_is_said(self):
            before = 'echo "#GEM 1 77 before" > gem.txt.$$; exec "$0" files'
            logs, said = self.run_program("sh", "-c", before, self.program)
            self.assertEqual(self.sizes(logs), [["77"]])  # and not one more in the log of another run
            self.assertRegex(said, r"^gem-log: the log lacks buffers of process \d+: Too many open files\n$")

        def test_no_memory_for_a_record_is_said(self):
            for left in "0", "1":  # for the names of the frames and for the record
                with self.subTest(left):
                    logs, said = self.run_program(self.program, "memory", left)
                    self.assertEqual(self.sizes(logs), [["524288", "8192"]])
                    self.assertRegex(said, r"^gem-log: the log lacks buffers of process \d+: Cannot allocate memory\n$")

        def test_a_full_disk_is_said(self):
            logs, _ = self.run_program()
            whole = os.path.getsize(os.path.join(self.folder, *logs))
            # Before a record, inside of its stack and in its last byte
            for size in 0, 100, whole - 1:
                with self.subTest(size):
                    _, said = self.run_program(preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (size, size)),
                                               restore_signals=False)
                    self.assertRegex(said, r"^gem-log: the log lacks buffers of process \d+: File too large\n$")

        def test_the_program_goes_on_when_nobody_reads_its_standard_error(self):
            read, write = os.pipe()
            os.close(read)
            self.run_program(gemlog=None, stderr=write)
            os.close(write)


if __name__ == "__main__":
    unittest.main()
