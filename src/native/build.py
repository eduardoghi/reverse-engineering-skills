#!/usr/bin/env python3
"""Build the tools written in Rust into bin/native/<os>-<arch>/, where the launchers look for them.

  python3 src/native/build.py [TOOL ...] [--target OS-ARCH] [--out DIR] [--offline] [--verify] [--max-glibc 2.28]
                              [--self-contained] [--launchers]
  python3 src/native/build.py --check TOOL

A tool is a crate in src/ with a [package.metadata.native] table, and without TOOL every one is built. The
toolchain comes from its rust-toolchain.toml and the dependencies from its Cargo.lock. An executable that
holds a path of this machine, or that asks for a DLL that isn't part of Windows, is refused. --verify also
builds a copy of the source in another directory and compares the bytes.

Beside each executable goes a record of its bytes and of the source that it was built from. --check compares it
with what is there now, and the launchers call it in a clone.

The program of src/entry starts the tools of bin/ on Windows. --launchers also copies it to bin/<name>.exe for each
tool that its `starts` names, which a release does by itself.

Windows executables are built for x86_64-pc-windows-gnu, which on Linux needs mingw-w64. --self-contained links them
with the linker and the C runtime that Rust publishes, which gives the same bytes on every machine. It needs the
rust-mingw component in the toolchain, which rustup installs only on Windows.
"""
import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
CPUS = {"amd64": "x86_64", "arm64": "aarch64"}
SYSTEMS = {"linux": "unknown-linux-gnu", "windows": "pc-windows-gnu", "darwin": "apple-darwin"}
# Besides the crate, what reaches the executable or decides how it is built.
SHARED = ("src/native/common", "src/native/build.py")
# Parts of a crate that don't.
APART = {"target", "tests", "reference", "README.md", "THIRD-PARTY-NOTICES"}
# The defaults of cargo for the release profile. They go in the command line with what the crate changes, because the
# environment and the config files win over its Cargo.toml.
PROFILE = {"opt-level": 3, "debug": False, "strip": "none", "debug-assertions": False, "overflow-checks": False,
           "lto": False, "panic": "unwind", "codegen-units": 16, "rpath": False}
# What the executables say instead of the source tree and of the cargo home.
SOURCE_NAME, CARGO_HOME_NAME = "/source", "/cargo"

# Shapes of a path under some user's account. They name no user, so they also find another machine's.
USER_PATHS = re.compile(r"[/\\](?:home|Users)[/\\]+[^/\\\x00-\x20]|[/\\]\.(?:cargo|rustup)[/\\]", re.IGNORECASE)
# What GNU ld reserves for the main thread. rust-lld alone gives half of it, and deep recursion would end sooner.
WINDOWS_STACK = 2 << 20
WINDOWS_DLLS = re.compile(r"(?:api-ms-win-[\w-]+|advapi32|bcrypt|bcryptprimitives|kernel32|msvcrt|ntdll|ole32|oleaut32"
                          r"|shell32|user32|userenv|ws2_32)\.dll", re.IGNORECASE)


class Tool:
    """A crate of a source tree, with the settings of its [package.metadata.native] table."""

    def __init__(self, name, root=ROOT):
        self.name, self.root, self.crate = name, root, root / "src" / name
        self.manifest = read_toml(self.crate / "Cargo.toml")
        self.settings = self.manifest["package"].get("metadata", {}).get("native")
        if self.settings is not None:
            self.bins = self.settings.get("bins", [name])
            self.systems = self.settings.get("systems", list(SYSTEMS))
            # Files outside of the crate that it includes, from the root of the repository.
            self.inputs = self.settings.get("inputs", [])

    def sources(self):
        """The files that decide what the executable is, sorted, from the root of the repository."""
        found = [path for path in self.crate.rglob("*") if path.relative_to(self.crate).parts[0] not in APART]
        for name in (*SHARED, *self.inputs):
            path = self.root / name
            found += path.rglob("*") if path.is_dir() else [path]
        return sorted(path.relative_to(self.root).as_posix() for path in found if not path.is_dir())

    def digest(self):
        """A digest of the names and contents of those files, the same for a checkout with CRLF."""
        total = hashlib.sha256()
        for name in self.sources():
            data = (self.root / name).read_bytes().replace(b"\r\n", b"\n")
            total.update(f"{hashlib.sha256(data).hexdigest()}  {name}\n".encode())
        return total.hexdigest()

    def copy(self, root):
        """The same tool in another root, with nothing but those files."""
        for name in self.sources():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.root / name, root / name)
        return Tool(self.name, root)


def fail(message):
    raise SystemExit(f"build: {message}")


def read_toml(path):
    return tomllib.loads(path.read_text(encoding="utf-8"))


def tools(root=ROOT):
    """Every tool of a source tree by its name."""
    found = (Tool(path.parent.name, root) for path in sorted(root.glob("src/*/Cargo.toml")))
    return {tool.name: tool for tool in found if tool.settings is not None}


def chosen(names):
    """The named tools, or every one."""
    known = tools()
    if unknown := [name for name in names if name not in known]:
        fail(f"{unknown[0]} is not one of the tools in Rust, which are {', '.join(known) or 'none yet'}")
    return [known[name] for name in names or known]


def host():
    system, machine = platform.system().lower(), platform.machine().lower()
    # Windows on ARM runs x86-64 executables, and there is no ARM build for it.
    arch = "amd64" if system == "windows" else {"x86_64": "amd64", "aarch64": "arm64"}.get(machine, machine)
    return f"{system}-{arch}"


def rust_target(target):
    system, _, arch = target.partition("-")
    if system not in SYSTEMS or arch not in CPUS or target == "windows-arm64":
        fail(f"there is no build for {target}")
    return f"{CPUS[arch]}-{SYSTEMS[system]}"


def file_name(name, target):
    return f"{name}.exe" if target.startswith("windows") else name


def executable(name, target, directory):
    return directory / target / file_name(name, target)


# How the pinned toolchain is called


def environment(offline):
    # Without this rustup downloads a toolchain that is missing.
    return {**os.environ, "CARGO_INCREMENTAL": "0", **({"RUSTUP_AUTO_INSTALL": "0"} if offline else {})}


def run(command, crate, env, **options):
    try:
        return subprocess.run(command, cwd=crate, env=env, check=True, encoding="utf-8", **options).stdout
    except FileNotFoundError:
        fail(f"{command[0]} is not on PATH, see https://rustup.rs")
    except subprocess.CalledProcessError as error:
        fail(f"{' '.join(command[:3])} ended with status {error.returncode}")


def toolchain(crate, env):
    """The pinned channel as an argument, the commit of its rustc and its sysroot."""
    channel = "+" + read_toml(crate / "rust-toolchain.toml")["toolchain"]["channel"]
    version = run(["rustc", channel, "-vV"], crate, env, stdout=subprocess.PIPE)
    sysroot = run(["rustc", channel, "--print", "sysroot"], crate, env, stdout=subprocess.PIPE)
    return channel, re.search(r"^commit-hash: (\w+)$", version, re.MULTILINE)[1], Path(sysroot.rstrip("\r\n"))


def cargo_home(crate):
    # A relative CARGO_HOME counts from the directory that cargo runs in.
    configured = os.environ.get("CARGO_HOME")
    return Path(os.path.abspath(crate / configured if configured else Path.home() / ".cargo"))


def remap_flags(source, home, sysroot, commit):
    # With the rust-src component, rustc names the standard library by its sources under the sysroot. Without it,
    # by the virtual name below, which is what both give here.
    library = sysroot / "lib" / "rustlib" / "src" / "rust"
    # rustc applies the last prefix that matches, so a directory inside another one comes after it.
    prefixes = sorted([(str(home), CARGO_HOME_NAME), (str(source), SOURCE_NAME), (str(library), f"/rustc/{commit}")],
                      key=lambda pair: len(pair[0]))
    return [f"--remap-path-prefix={directory}={name}" for directory, name in prefixes]


def windows_flags(sysroot, self_contained):
    # The symbols of import libraries have the path of a temporary directory in their names.
    flags = ["-Cstrip=symbols"]
    if not self_contained:
        return [*flags, "-Clink-arg=-Wl,--no-insert-timestamp"]
    if not (sysroot / "lib" / "rustlib" / rust_target("windows-amd64") / "lib" / "self-contained" / "libmingw32.a").is_file():
        fail("--self-contained needs the rust-mingw component in the toolchain")
    return [*flags, "-Clinker=rust-lld", "-Clinker-flavor=ld.lld", "-Clink-self-contained=yes",
            "-Clink-arg=--no-insert-timestamp", f"-Clink-arg=--stack={WINDOWS_STACK}"]


def compile_tool(tool, target, work, offline, self_contained):
    """Build the executables of a tool and return their paths by name, with the sysroot."""
    env, triple = environment(offline), rust_target(target)
    channel, commit, sysroot = toolchain(tool.crate, env)
    flags = remap_flags(tool.root, cargo_home(tool.crate), sysroot, commit)
    if target.startswith("windows"):
        flags += windows_flags(sysroot, self_contained)
    # This variable wins over RUSTFLAGS and over every config file, so no flag of the machine reaches rustc.
    env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join(flags)
    common = ["--release", "--frozen" if offline else "--locked", "--target", triple, "--target-dir", str(work)]
    if work.exists():
        # Cargo goes by the dates of the files, and one that came back with an old date would not be compiled.
        run(["cargo", channel, "clean", "--package", tool.name, *common], tool.crate, env)
    profile = PROFILE | tool.manifest.get("profile", {}).get("release", {})
    settings = [f"profile.release.{key}={json.dumps(value)}" for key, value in profile.items() if key in PROFILE]
    words = [("--config", setting) for setting in settings] + [("--bin", name) for name in tool.bins]
    run(["cargo", channel, "build", *common, *(word for pair in words for word in pair)], tool.crate, env)
    return {name: work / triple / "release" / file_name(name, target) for name in tool.bins}, sysroot


# What an executable may not hold


def host_directories(tool, work, sysroot):
    home = Path.home()
    named = (("the source tree", tool.root), ("the cargo home", cargo_home(tool.crate)),
             ("the rustup home", os.environ.get("RUSTUP_HOME") or home / ".rustup"), ("the sysroot", sysroot),
             ("the home directory", home), ("the build directory", work))
    # A filesystem root is part of every path, and a directory with a virtual name is what the remaps write.
    return [(label, form) for label, path in named for form in sorted({os.path.abspath(path), os.path.realpath(path)})
            if os.path.dirname(form) != form and form not in (SOURCE_NAME, CARGO_HOME_NAME)]


def host_paths(data, directories):
    """Name the kinds of machine path that `data` holds, without repeating any of them."""
    found = set()
    views = [("8-bit", data.decode("latin-1"))]
    views += [("UTF-16", data[start:].decode("utf-16-le", "replace")) for start in (0, 1)]
    for encoding, text in views:
        lowered = text.lower()
        for label, directory in directories:
            forms = [directory, directory.replace("\\", "/"), directory.replace("/", "\\")]
            if len(re.findall(r"[/\\]", directory)) > 1:
                # As dlltool names a symbol, byte by byte. A directory such as /root would be part of other names.
                forms.append(re.sub(rb"[^0-9A-Za-z]", b"_", directory.encode()).decode())
            for form in forms:
                if encoding == "8-bit":
                    form = form.encode().decode("latin-1")
                if form.lower() in lowered:
                    found.add(f"{label} ({encoding})")
        if USER_PATHS.search(text):
            found.add(f"a user directory ({encoding})")
    return sorted(found)


def imported_dlls(data):
    """The names in the import table of a 64-bit PE file."""
    header = struct.unpack_from("<I", data, 0x3C)[0]
    count, optional = struct.unpack_from("<6xH12xH", data, header)
    sections = [struct.unpack_from("<8x4I", data, header + 24 + optional + 40 * index) for index in range(count)]

    def offset(address):
        return next(address - start + raw for _, start, size, raw in sections if start <= address < start + size)

    entry, names = struct.unpack_from("<I", data, header + 24 + 120)[0], []
    while entry and (name := struct.unpack_from("<12xI", data, offset(entry) + 20 * len(names))[0]):
        names.append(data[offset(name):data.index(b"\0", offset(name))].decode("latin-1"))
    return names


def reserved_stack(data):
    """The bytes that a 64-bit PE file reserves for the stack of its main thread."""
    return struct.unpack_from("<Q", data, struct.unpack_from("<I", data, 0x3C)[0] + 24 + 72)[0]


def required_glibc(data):
    """The newest version of glibc that an ELF file names, as (2, 28)."""
    return max(((int(major), int(minor)) for major, minor in re.findall(rb"GLIBC_(\d+)\.(\d+)", data)), default=(0, 0))


def problems(data, target, directories, max_glibc):
    """Why an executable can't be delivered."""
    found = [f"it holds a path of this machine, {kind}" for kind in host_paths(data, directories)]
    if target.startswith("windows"):
        found += [f"it needs {name}, which isn't part of Windows" for name in imported_dlls(data)
                  if not WINDOWS_DLLS.fullmatch(name)]
        if reserved_stack(data) != WINDOWS_STACK:
            found.append(f"it reserves {reserved_stack(data)} bytes of stack, and not {WINDOWS_STACK}")
    if target.startswith("linux") and max_glibc and required_glibc(data) > max_glibc:
        found.append("it needs glibc {}.{}".format(*required_glibc(data)))
    return found


# What the command does


def note(path):
    """Where the record of an executable is."""
    return path.with_name(path.name + ".source")


def record(digest, data):
    """The digest of the source of an executable and the one of its bytes."""
    return f"{digest}\n{hashlib.sha256(data).hexdigest()}\n"


def install(data, digest, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    # Whatever stops this midway leaves an executable without a record, which the launchers refuse in a clone.
    note(destination).unlink(missing_ok=True)
    handle, temporary = tempfile.mkstemp(dir=destination.parent)
    try:
        with open(handle, "wb") as output:
            output.write(data)
        os.chmod(temporary, 0o755)
        os.replace(temporary, destination)
    except BaseException:
        os.unlink(temporary)
        raise
    note(destination).write_text(record(digest, data), encoding="utf-8")


def build(tool, target, out, offline=False, verify=False, max_glibc=None, self_contained=False):
    # Read before the compilation, so an edit made meanwhile leaves an executable that is refused.
    digest = tool.digest()
    # A directory that cargo makes itself. It refuses to clean one that was there before it.
    work = Path(os.environ.get("CARGO_TARGET_DIR") or tool.crate / "target").resolve() / "native"
    paths, sysroot = compile_tool(tool, target, work, offline, self_contained)
    built = {name: path.read_bytes() for name, path in paths.items()}
    for name, data in built.items():
        if found := problems(data, target, host_directories(tool, work, sysroot), max_glibc):
            fail(f"{name} for {target} is refused, because " + " and ".join(found))
    if verify:
        with tempfile.TemporaryDirectory(prefix="native-verify-") as directory:
            place = Path(directory).resolve()
            again, _ = compile_tool(tool.copy(place / "another place"), target, place / "out", offline, self_contained)
            for name, path in again.items():
                if path.read_bytes() != built[name]:
                    fail(f"{name} for {target} differs between two source trees")
    for name, data in built.items():
        install(data, digest, executable(name, target, out))
        print(f"{hashlib.sha256(data).hexdigest()}  {target}/{file_name(name, target)}", flush=True)


def place_launchers(tool, target, out):
    """Copy the program that starts other tools to bin/<name>.exe for each one, and return how many it placed."""
    placed = 0
    for name in tool.bins:
        data = executable(name, target, out).read_bytes()
        for started in tool.settings.get("starts", []):
            (tool.root / "bin" / file_name(started, target)).write_bytes(data)
            placed += 1
    return placed


def check(tool, path):
    """Why an executable isn't the one of the source, or None."""
    try:
        recorded, expected = note(path).read_text(encoding="utf-8"), record(tool.digest(), path.read_bytes())
    except FileNotFoundError:
        return "there is no record of the source that the executable was built from"
    if recorded.split("\n")[0] != expected.split("\n")[0]:
        return "the executable was built from another version of the source"
    return None if recorded == expected else "the executable isn't the one that build.py wrote"


def glibc(text):
    major, minor = text.split(".")
    return int(major), int(minor)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("tool", nargs="*")
    parser.add_argument("--target", metavar="OS-ARCH", default=host(), help="linux-amd64, windows-amd64 and so on")
    parser.add_argument("--out", type=Path, default=ROOT / "bin" / "native")
    parser.add_argument("--offline", action="store_true", help="download no crate and no toolchain")
    parser.add_argument("--verify", action="store_true", help="build a copy of the source elsewhere and compare")
    parser.add_argument("--max-glibc", type=glibc, metavar="2.N", help="refuse an executable that needs a newer one")
    parser.add_argument("--self-contained", action="store_true", help="link Windows executables with what Rust publishes")
    parser.add_argument("--check", action="store_true", help="only say whether the executable is the one of the source")
    parser.add_argument("--launchers", action="store_true", help="copy the program that starts the tools to bin/")
    args = parser.parse_args()
    placed = 0
    for tool in chosen(args.tool):
        if args.target.split("-")[0] not in tool.systems:
            if args.tool:
                fail(f"{tool.name} doesn't run on {args.target}")
        elif args.check:
            for name in tool.bins:
                if why := check(tool, executable(name, args.target, args.out)):
                    print(f"{tool.name}: {why}. To build it, run: {Path(sys.executable).name} "
                          f'"{Path(__file__).resolve()}" {tool.name}', file=sys.stderr)
                    return 1
        else:
            build(tool, args.target, args.out.resolve(), args.offline, args.verify, args.max_glibc, args.self_contained)
            if args.launchers:
                placed += place_launchers(tool, args.target, args.out.resolve())
    if args.launchers and not args.check and not placed:
        fail(f"no program that starts other tools was built for {args.target}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
