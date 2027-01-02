#!/usr/bin/env python3
"""Build the tools in Rust for a release, in a container that gives the same bytes on every machine.

  python3 src/release/container.py --out DIR [--windows-only] [TOOL ...]

Writes DIR/<os>-<arch>/ and DIR/licenses/. Without TOOL it builds the tools whose launcher is in bin/ and the
program of src/entry, which starts the tools on Windows. It needs
Linux and Docker, and no Rust. --windows-only does without the container, and needs a C compiler for the build
scripts of the crates. The Windows executables have the same bytes, because nothing of the image is in them.

IMAGE has the C compiler and the glibc that the Linux executables are linked with. ARCHIVES has the Rust toolchain,
and in it the linker and the C runtime of the Windows ones. Nothing else of the machine takes part. One container
downloads the toolchain and the crates, each checked against a hash in this repository, and another one, without a
network, compiles.

RELEASE_IMAGE_FROM names another registry and repository with the same image. Its digest stays the one of IMAGE.
"""
import argparse
import hashlib
import os
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "src" / "native"))
import build as crates  # noqa: E402
from build import file_name  # noqa: E402

TARGETS = ("linux-amd64", "windows-amd64")
MAX_GLIBC = "2.28"
# The tag 2026.12.19-1.
IMAGE = "quay.io/pypa/manylinux_2_28_x86_64@sha256:70ef1f19865cfe172f19bc340a8937d119f29a00822803ae3f1880a6e5ae4de7"
PYTHON = "/opt/python/cp314-cp314/bin/python"
# The version that every crate has to pin. The hashes are in SERVER/channel-rust-<version>.toml, as xz_hash.
RUST = "1.99.0"
SERVER = "https://static.rust-lang.org/dist/2026-10-01"
ARCHIVES = {
    "rustc-1.99.0-x86_64-unknown-linux-gnu": "77171ba2a0345fdf2abc4fedda55d6de078dae7a68527c28be8c77dcc9604bd5",
    "cargo-1.99.0-x86_64-unknown-linux-gnu": "d7674918d28093097614cd9728b6ca60db9ea3038f640f0bd1e9a4188c7568ce",
    "rust-std-1.99.0-x86_64-unknown-linux-gnu": "3e58dff2d0b72196b5ea4e90536e174d400de88564a52694686b81e091169933",
    "rust-std-1.99.0-x86_64-pc-windows-gnu": "a2382bf189d5621e09db647da419a8e1d4c604d60941cb116da00ce34042b1dd",
    # The C runtime and the import libraries, which rustup installs only on Windows.
    "rust-mingw-1.99.0-x86_64-pc-windows-gnu": "ad2b4b41362a99a86e20a8dbcec4be81b99f2d507f6408a72c7a139bc1919080",
    # llvm-ar, which is also a dlltool. rustc runs it for crates that import a DLL by its name.
    "llvm-tools-1.99.0-x86_64-unknown-linux-gnu": "91a6db5668c08ee68e330e5b0fda27c11b79b90592627e89f7c5db12af2ff0ba",
}
# In the output, the licenses of the standard library, as the toolchain has them.
RUST_NOTICES = "licenses/rust-library.html"
# The licenses of what IMAGE and ARCHIVES put into an executable, from the root of the plugin.
EVERYWHERE = ["bin/native/" + RUST_NOTICES, "src/native/notices/rust-library-crates", "src/native/notices/gcc-runtime"]
NOTICES = {
    "linux-amd64": [*EVERYWHERE, "src/native/notices/glibc-startup"],
    "windows-amd64": [*EVERYWHERE, "src/native/notices/mingw-w64-runtime"],
}
# Where the source tree and the temporary directory are inside of the container.
INSIDE = Path("/source"), Path("/work")


def fail(message):
    sys.exit(f"container: {message}")


def switched(source):
    """The tools in Rust that the plugin of a source tree runs, by name. Their launchers in bin/ share launch.sh."""
    def launched(path):
        return path.is_file() and b"/native/launch.sh" in path.read_bytes()

    return {name: tool for name, tool in crates.tools(source).items() if launched(source / "bin" / name)}


def released(source):
    """The tools in Rust that a release of a source tree holds, which are the ones that the plugin runs and the program
    that starts its tools on Windows."""
    starters = {name: tool for name, tool in crates.tools(source).items() if tool.settings.get("starts")}
    return switched(source) | starters


def targets(tool):
    return [target for target in TARGETS if target.split("-")[0] in tool.systems]


# On the machine


def step(name, work, tools, *options):
    (source, inner), image = INSIDE, IMAGE
    if other := os.environ.get("RELEASE_IMAGE_FROM"):
        image = f"{other}@{IMAGE.split('@')[1]}"
    running = f"{work.name}-{name}"  # The name of the temporary directory is random
    # As this user, so that the temporary directory can be removed. Docker downloads an image that it doesn't have.
    command = ["docker", "run", "--rm", "--name", running, "--platform", "linux/amd64", "--user", f"{os.getuid()}:{os.getgid()}", *options,
               "--mount", f"type=bind,source={ROOT},target={source},readonly", "--mount", f"type=bind,source={work},target={inner}",
               "--workdir", str(inner), "--entrypoint", PYTHON, image,
               "-B", f"{source}/src/release/container.py", "--inside", name, *tools]
    try:
        status = subprocess.run(command, stdout=sys.stderr).returncode
    except FileNotFoundError:
        fail("docker is not on PATH, and a release builds the tools in Rust in a container. See src/release/README.md")
    except BaseException:
        # Interrupted. The container outlives the docker command that started it. To wait for its removal can take minutes.
        subprocess.run(["docker", "kill", running], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        raise
    # Docker uses these three when nothing ran in the container.
    if status in (125, 126, 127):
        fail(f"docker can't run {PYTHON} of {image}. Its message is above, and src/release/README.md says what to do "
             "when the image is gone")
    if status:
        fail(f"the step {name} failed in {image}, with status {status}")


def build(tools, out, windows_only=False):
    if sys.platform != "linux":
        fail("the tools in Rust of a release are built on Linux")
    for tool in tools:
        channel = crates.read_toml(tool.crate / "rust-toolchain.toml")["toolchain"]["channel"]
        if channel != RUST:
            fail(f"{tool.name} pins Rust {channel}, and ARCHIVES has {RUST}")
    names = [tool.name for tool in tools if not windows_only or "windows" in tool.systems]
    with tempfile.TemporaryDirectory(prefix="release-container-") as directory:
        work = Path(directory).resolve()
        if windows_only:
            for name in ("fetch", "compile"):
                run_step(name, names, ROOT, work, ["windows-amd64"])
        else:
            step("fetch", work, names)
            step("compile", work, names, "--network", "none")
        shutil.copytree(work / "out", out, dirs_exist_ok=True)


# Inside of the container, or without one for Windows


def install(name, digest, rust):
    """Unpack an archive of the toolchain, whose files are in <name>/<component>/."""
    path = rust.with_name("archive.tar.xz")
    try:
        with urllib.request.urlopen(f"{SERVER}/{name}.tar.xz", timeout=60) as response, open(path, "wb") as output:
            shutil.copyfileobj(response, output)
    except OSError as error:
        fail(f"{SERVER}/{name}.tar.xz can't be downloaded, {error}")
    with open(path, "rb") as data:
        if (found := hashlib.file_digest(data, "sha256").hexdigest()) != digest:
            fail(f"{SERVER}/{name}.tar.xz has the SHA-256 {found}, and not {digest}")
    with tarfile.open(path) as archive:
        for member in archive:
            inner = member.name.split("/", 2)[2:]
            if inner and inner[0].startswith(("bin/", "lib/", "share/doc/rust/")):
                archive.extract(member.replace(name=inner[0]), rust, filter="tar")
    path.unlink()


def fetch(names, source, work):
    rust, commands = work / "rust", work / "bin"
    for name, digest in ARCHIVES.items():
        print(f"container: {name}", flush=True)
        install(name, digest, rust)
    commands.mkdir()
    for command in ("cargo", "rustc"):
        # build.py names the toolchain, as rustup takes it. Any other name reaches the command, which refuses it.
        (commands / command).write_text(f'#!/bin/sh\n[ "$1" != +{RUST} ] || shift\nexec {rust}/bin/{command} "$@"\n')
        (commands / command).chmod(0o755)
    (commands / "x86_64-w64-mingw32-dlltool").symlink_to(rust / "lib/rustlib/x86_64-unknown-linux-gnu/bin/llvm-ar")
    for name in names:
        subprocess.run(["cargo", "fetch", "--locked", "--manifest-path", source / "src" / name / "Cargo.toml"], check=True)


def compile_all(names, source, work, wanted):
    if "linux-amd64" in wanted and (glibc := os.confstr("CS_GNU_LIBC_VERSION")) != f"glibc {MAX_GLIBC}":
        fail(f"the image has {glibc}, and not glibc {MAX_GLIBC}")
    known, out = crates.tools(source), work / "out"
    tools = [known[name] for name in names]
    for target in wanted:
        if chosen := [tool.name for tool in tools if target in targets(tool)]:
            subprocess.run([sys.executable, "-B", source / "src/native/build.py", *chosen, "--target", target, "--out", out,
                            "--offline", "--self-contained", "--max-glibc", MAX_GLIBC], check=True)
    # They only serve a clone.
    for path in out.glob("*/*.source"):
        path.unlink()
    (out / RUST_NOTICES).parent.mkdir()
    shutil.copyfile(work / "rust/share/doc/rust/COPYRIGHT-library.html", out / RUST_NOTICES)


def run_step(name, names, source, work, wanted):
    os.environ |= {"HOME": f"{work}/home", "PATH": f"{work}/bin:{os.environ['PATH']}", "CARGO_HOME": f"{work}/cargo",
                   "CARGO_TARGET_DIR": f"{work}/target"}
    try:
        if name == "fetch":
            fetch(names, source, work)
        else:
            compile_all(names, source, work, wanted)
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("tool", nargs="*")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--windows-only", action="store_true")
    parser.add_argument("--inside", choices=("fetch", "compile"), help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.inside:
        run_step(args.inside, args.tool, *INSIDE, TARGETS)
    elif not args.out:
        parser.error("--out is required")
    else:
        # So that an interruption by these signals also ends the container and removes the temporary directory.
        for number in (signal.SIGTERM, getattr(signal, "SIGHUP", signal.SIGTERM)):  # Windows has no SIGHUP
            if signal.getsignal(number) != signal.SIG_IGN:  # As nohup leaves it
                signal.signal(number, lambda received, _: sys.exit(128 + received))
        build(crates.chosen(args.tool) if args.tool else list(released(ROOT).values()), args.out, args.windows_only)


if __name__ == "__main__":
    main()
