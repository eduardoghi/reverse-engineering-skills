// gcc -shared -fPIC -O1 -pthread -o gem-log.so gem-log.c -ldl
// GEMLOG="$PWD/gem.txt" LD_PRELOAD="$PWD/gem-log.so" ./program
//
// A program and the ones it starts share GEMLOG, so each one writes a file of its own, gem.txt.<pid>.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <drm/i915_drm.h>
#include <errno.h>
#include <execinfo.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

enum { FRAMES = 64, APPEND = O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC };

static int (*real)(int, unsigned long, ...);
static pthread_once_t started = PTHREAD_ONCE_INIT;
static char path[PATH_MAX + 32]; // More than the kernel takes, so that a long name fails instead of losing its end
static int out = -1;
static struct stat made;

// Says so once, unless nobody reads standard error, since writing to such a pipe kills the program.
static void lost(const char *why) {
    static atomic_flag said = ATOMIC_FLAG_INIT;
    struct pollfd error = {.fd = STDERR_FILENO};
    if (!atomic_flag_test_and_set(&said) && !poll(&error, 1, 0))
        dprintf(STDERR_FILENO, "gem-log: the log lacks buffers of process %d: %s\n", getpid(), why);
}

// Creates the log. One that is already there stays, since it can be of an earlier run or of a process in another
// namespace, where the numbers repeat.
static void start(void) {
    const char *name = getenv("GEMLOG");
    if (!name || !*basename(name)) {
        lost("GEMLOG doesn't name a file");
        return;
    }
    snprintf(path, sizeof path, "%s.%d", name, getpid());
    for (int n = 1; (out = open(path, APPEND | O_EXCL, 0600)) < 0 && errno == EEXIST; n++)
        snprintf(path, sizeof path, "%s.%d.%d", name, getpid(), n);
    if (out < 0) lost(strerror(errno));
    else fstat(out, &made);
}

static void add(const char *text, size_t left) {
    if (out < 0) return; // A log that has the name is of another run
    // The log stays open, for a program that enters a sandbox. But one can also close every descriptor and give the
    // number of this one to a file of its own.
    struct stat now;
    int replaced = fstat(out, &now) || now.st_dev != made.st_dev || now.st_ino != made.st_ino;
    int fd = replaced ? open(path, APPEND, 0600) : out;
    // One write, so that the records of other threads and of a fork don't mix. A full disk can take only a part of it,
    // and then another one says why.
    while (fd >= 0 && left) {
        ssize_t n = write(fd, text, left);
        if (n <= 0) break;
        text += n;
        left -= n;
    }
    if (left) lost(strerror(errno));
    // One that got the number of the log back stays, since other threads can already be writing to it.
    if (fd != out) close(fd);
}

static void record(unsigned long long size, void **frames, int n) {
    char **lines = backtrace_symbols(frames, n), name[32] = "";
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    prctl(PR_GET_NAME, name);
    size_t length = 128; // More than the first line takes
    for (int i = 0; lines && i < n; i++) length += strlen(lines[i]) + 1;
    char *text = lines ? malloc(length) : NULL, *end = text;
    if (text) {
        end += sprintf(end, "#GEM %ld %llu %s\n", (long)t.tv_sec, size, name);
        for (int i = 0; i < n; i++) end += sprintf(end, "%s\n", i < FRAMES ? lines[i] : "...");
        add(text, end - text);
    } else {
        lost(strerror(errno));
    }
    free(text);
    free(lines);
}

int ioctl(int fd, unsigned long req, ...) {
    va_list ap;
    va_start(ap, req);
    void *arg = va_arg(ap, void *);
    va_end(ap);
    if (!real) real = dlsym(RTLD_NEXT, "ioctl");
    int ret = real(fd, req, arg);
    // Mesa creates buffers with GEM_CREATE_EXT, the Intel media driver with the older GEM_CREATE.
    // Both start with the size, which the kernel rounds up to what it allocated.
    if ((req == DRM_IOCTL_I915_GEM_CREATE_EXT || req == DRM_IOCTL_I915_GEM_CREATE) && ret == 0) {
        int saved = errno;
        void *frames[FRAMES + 1];
        int n = backtrace(frames, FRAMES + 1);
        pthread_once(&started, start);
        record(((struct drm_i915_gem_create *)arg)->size, frames, n);
        errno = saved;
    }
    return ret;
}
