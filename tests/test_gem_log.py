"""Tests for bin/gem-log.c, which only builds and runs on Linux.

The library is compiled here and preloaded in front of a stand-in for the kernel, another
preloaded library whose ioctl succeeds and rounds the size up, so no GPU is needed. Run with
`python3 -m unittest discover -s tests`. Needs gcc and the DRM headers of the kernel.
"""
import os
import subprocess
import sys
import tempfile
import unittest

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
#include <sys/ioctl.h>
int main(void) {
    struct drm_i915_gem_create old = {.size = 524288};
    struct drm_i915_gem_create_ext new = {.size = 5000};
    struct drm_gem_close close = {0};
    ioctl(3, DRM_IOCTL_I915_GEM_CREATE, &old);
    ioctl(3, DRM_IOCTL_I915_GEM_CREATE_EXT, &new);
    ioctl(3, DRM_IOCTL_GEM_CLOSE, &close);
    return 0;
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
            for command in (["gcc", "-shared", "-fPIC", "-O1", "-o", cls.library, SOURCE, "-ldl"],
                            ["gcc", "-shared", "-fPIC", "-O1", "-o", cls.kernel, os.path.join(folder, "kernel.c")],
                            ["gcc", "-O1", "-o", cls.program, os.path.join(folder, "program.c")]):
                subprocess.run(command, check=True, capture_output=True)

        @classmethod
        def tearDownClass(cls):
            cls.tmp.cleanup()

        def test_buffers_of_both_create_requests_are_logged(self):
            log = os.path.join(self.tmp.name, "gem.txt")
            env = dict(os.environ, GEMLOG=log, LD_PRELOAD=f"{self.library} {self.kernel}")
            subprocess.run([self.program], check=True, env=env, timeout=60)
            with open(log) as source:
                heads = [line.split()[2] for line in source if line.startswith("#GEM ")]
            # The size the kernel gave back, the older request first, and nothing for GEM_CLOSE.
            self.assertEqual(heads, ["524288", "8192"])


if __name__ == "__main__":
    unittest.main()
