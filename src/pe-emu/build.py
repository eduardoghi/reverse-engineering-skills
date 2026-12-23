#!/usr/bin/env python3
"""Build pe-emu into bin/native/<os>-<arch>/ with the pinned toolchain and lockfile.

It needs rustup, a C compiler, CMake, Ninja, libclang and, on Linux, pkg-config, since the Unicorn emulator is
compiled from the C sources of its crate. On Windows, the build tools of Visual Studio have all but libclang, which
also comes with `python -m pip install libclang`.
"""

import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import tomllib

import notices

HERE = Path(__file__).resolve().parent
NATIVE = HERE.parent.parent / "bin" / "native"
SOURCES = ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "src", ".cargo")
WINDOWS = os.name == "nt"
# What the executable says instead of the source tree and of the cargo home.
SOURCE_NAME, CARGO_HOME_NAME = "/pe-emu", "/cargo"
# Variables of a machine that change a tool or its options, which stay out of the build. They are the flags and tools
# that cc and CMake read, also under a name with the target, what bindgen and clang add, a rustc that is not the pinned
# one, and every setting of Cargo but where its files are, how many jobs it runs and how it reaches a registry. INCLUDE,
# LIB and PATH stay, since a prompt of Visual Studio says where its compiler is with them.
FOREIGN = re.compile(
    r"FLAGS|^_?(CL|LINK)_?$|^CCC_OVERRIDE_OPTIONS$"
    r"|^((HOST|TARGET)_)?(CMAKE|(CC|CXX|AR|RANLIB|RC|NVCC|CXXSTDLIB|ASM(_MASM)?)(_|$))"
    r"|^(CRATE_CC_|BINDGEN_|RUSTC)|^(RUSTFMT|CLANG_PATH|CROSS_COMPILE)$|_DEPLOYMENT_TARGET$"
    r"|^CARGO_(?!(HOME$|TARGET_DIR$|BUILD_JOBS$|HTTP_|NET_|REGISTR|TERM_))", re.IGNORECASE)
# The tables of a Cargo configuration, the keys of its table for the build and the names in its table of variables that
# change nothing in what comes out. Anything else there can.
HARMLESS = {"alias", "cache", "cargo-new", "credential-alias", "doc", "future-incompat-report", "http", "install", "net",
            "registries", "registry", "resolver", "term"}
HARMLESS_IN_BUILD = {"build-dir", "incremental", "jobs", "rustdoc", "rustdocflags", "rustflags", "target", "target-dir",
                     "warnings"}
HARMLESS_IN_ENV = {"LIBCLANG_PATH", "LLVM_CONFIG_PATH", "UNICORN_NO_PKG_CONFIG", "WINEPREFIX"}

# Said after Cargo fails, since a check ahead would have to guess where the compiler and libclang are looked for.
REQUIREMENTS = """pe-emu build: cargo failed, and its messages above say why.
The build needs a C compiler, libclang and, on Linux, pkg-config:
  Windows  the build tools of Visual Studio with the C++ workload, and `python -m pip install libclang`
  Linux    gcc, pkg-config and libclang-dev (or clang) from the distribution"""

# Shapes of a path under some user's account. They name no user, so they also find another host's.
USER_PATHS = (
    r"[/\\](?:home|Users)[/\\]+[^/\\\x00-\x20]",
    r"[/\\]\.(?:cargo|rustup)[/\\]",
)


def toolchain():
    """Return the pinned channel, the host triple, the commit of its rustc and its sysroot."""
    if not shutil.which("rustup"):
        raise SystemExit("pe-emu build: rustup not found. Install it from https://rustup.rs")
    channel = tomllib.loads((HERE / "rust-toolchain.toml").read_text(encoding="utf-8"))["toolchain"]["channel"]

    def rustc(*arguments):
        return subprocess.check_output(["rustc", f"+{channel}", *arguments], cwd=HERE, encoding="utf-8")

    version = dict(line.split(": ", 1) for line in rustc("-vV").splitlines() if ": " in line)
    return channel, version["host"], version["commit-hash"], Path(rustc("--print", "sysroot").rstrip("\r\n"))


def cargo_home(source):
    configured = os.environ.get("CARGO_HOME")
    return Path(os.path.abspath(source / configured if configured else Path.home() / ".cargo"))


def rust_flags(source, home, sysroot, commit):
    # With the rust-src component, rustc names the standard library by its sources under the sysroot. Without it,
    # by the virtual name below, which is what both give here.
    library = sysroot / "lib" / "rustlib" / "src" / "rust"
    # rustc applies the last prefix that matches, so a directory inside another one comes after it.
    prefixes = sorted([(str(home), CARGO_HOME_NAME), (str(source), SOURCE_NAME), (str(library), f"/rustc/{commit}")],
                      key=lambda pair: len(pair[0]))
    flags = [f"--remap-path-prefix={directory}={name}" for directory, name in prefixes]
    # The C runtime goes inside, so the executable runs on a Windows without the redistributable of Visual C++.
    # The linker writes a hash of the contents in place of the time of the build.
    return flags + ["-Ctarget-feature=+crt-static", "-Clink-arg=/Brepro"] if WINDOWS else flags


def c_flags(home):
    """The same for the paths that __FILE__ leaves in Unicorn."""
    if WINDOWS:
        # Quoted once for the cc crate and once more for CMake, since the home of a user can have a space.
        return " ".join(f"'\"/d1trimfile:{form}\"'" for form in (f"{home}\\\\", f"{home.as_posix()}/"))
    # The configure script of QEMU gets these flags too and can't take a quoted one.
    return "" if re.search(r"\s", str(home)) else f"-ffile-prefix-map={home}={CARGO_HOME_NAME}"


def with_native_tools(env):
    """Point the build at the CMake, Ninja and libclang that are installed but not on PATH."""
    if WINDOWS and not (shutil.which("cmake") and shutil.which("ninja")):
        vswhere = Path(os.environ.get("ProgramFiles(x86)", "")) / "Microsoft Visual Studio" / "Installer" / "vswhere.exe"
        if vswhere.is_file():
            command = [vswhere, "-products", "*", "-latest", "-property", "installationPath"]
            studio = Path(subprocess.check_output(command, encoding="oem").strip())
            tools = studio / "Common7" / "IDE" / "CommonExtensions" / "Microsoft" / "CMake"
            env["PATH"] = os.pathsep.join([str(tools / "CMake" / "bin"), str(tools / "Ninja"), env["PATH"]])
    wheel = importlib.util.find_spec("clang")
    if "LIBCLANG_PATH" not in env and wheel and wheel.submodule_search_locations:
        native = Path(wheel.submodule_search_locations[0]) / "native"
        if native.is_dir():
            env["LIBCLANG_PATH"] = str(native)
    missing = [tool for tool in ("cmake", "ninja") if not shutil.which(tool, path=env["PATH"])]
    if missing:
        raise SystemExit(f"pe-emu build: {' and '.join(missing)} not found. Install them, or put them on PATH")


def environment():
    """The variables for a run of Cargo, without those of the machine that change what it makes."""
    env = {name: value for name, value in os.environ.items() if not FOREIGN.search(name)}
    with_native_tools(env)
    return env


def cargo(channel, arguments, source, env):
    try:
        subprocess.run(["cargo", f"+{channel}", *arguments], cwd=source, env=env, check=True)
    except subprocess.CalledProcessError:
        raise SystemExit(REQUIREMENTS) from None


def build(source, target, pinned, offline):
    channel, triple, commit, sysroot = pinned
    home = cargo_home(source)
    env = environment()
    env["CARGO_INCREMENTAL"] = "0"
    # The machine can have one folder for the parts of every build, and the second one would then reuse the first.
    env["CARGO_BUILD_BUILD_DIR"] = str(target)
    # This variable also wins over the flags in config files.
    env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join(rust_flags(source, home, sysroot, commit))
    env["CFLAGS"], env["CC_SHELL_ESCAPED_FLAGS"] = c_flags(home), "1"
    arguments = ["build", "--frozen" if offline else "--locked", "--release", "--target", triple,
                 "--target-dir", str(target)]
    cargo(channel, arguments, source, env)
    return target / triple / "release" / ("pe-emu.exe" if WINDOWS else "pe-emu")


def run_tests(channel, offline):
    """Run the tests of the crate with the tools that a build uses. Return the exit status of Cargo."""
    arguments = ["test", "--frozen" if offline else "--locked", "--release"]
    env = environment()
    # Compiled apart, so that a test that fails isn't taken for a tool that is missing
    cargo(channel, [*arguments, "--no-run"], HERE, env)
    return subprocess.run(["cargo", f"+{channel}", *arguments], cwd=HERE, env=env).returncode


def configurations(*sources):
    """The configuration files that Cargo reads for builds in these folders, without the ones of the sources."""
    folders = [folder for source in sources
               for folder in (cargo_home(source), *(parent / ".cargo" for parent in source.parents))]
    files = [folder / name for folder in dict.fromkeys(folders) for name in ("config.toml", "config")]
    return [file for file in files if file.is_file()]


def foreign_settings(files):
    """Name what these files have that can change the executable. Nothing in a command overrides a whole profile or a
    dependency that is taken from elsewhere, and two builds that agree would both have it."""
    found = []
    for file in files:
        settings = tomllib.loads(file.read_text(encoding="utf-8"))
        names = [name for name in settings if name not in HARMLESS | {"build", "env"}]
        names += [f"build.{name}" for name in settings.get("build", {}) if name not in HARMLESS_IN_BUILD]
        names += [f"env.{name}" for name in settings.get("env", {}) if name.upper() not in HARMLESS_IN_ENV]
        found += [f"{name} in {file}" for name in names]
    return found


def changed_sources(source, home):
    """Name the files of the dependencies that differ from the archives of the lockfile. Cargo unpacks an archive
    once and never looks at the result again, so two builds that agree would both have the change."""
    lock = tomllib.loads((source / "Cargo.lock").read_text(encoding="utf-8"))
    checksums = {f"{crate['name']}-{crate['version']}": crate.get("checksum") for crate in lock["package"]}
    changed = []
    for folder in sorted((home / "registry" / "src").glob("*/*")):
        if not checksums.get(folder.name):
            continue
        archive = home / "registry" / "cache" / folder.parent.name / f"{folder.name}.crate"
        if not archive.is_file() or digest(archive) != checksums[folder.name]:
            changed.append(archive.name)
            continue
        with tarfile.open(archive) as stream:
            packed = {member.name: stream.extractfile(member).read() for member in stream if member.isfile()}
        unpacked = {path.relative_to(folder.parent).as_posix(): path for path in folder.rglob("*") if path.is_file()}
        unpacked.pop(f"{folder.name}/.cargo-ok", None)      # Cargo leaves it when it is done
        changed += [name for name in sorted(packed.keys() | unpacked.keys())
                    if name not in packed or name not in unpacked or unpacked[name].read_bytes() != packed[name]]
    return changed


def platform_directory(triple):
    arch, system = triple.split("-", 1)
    arches = {"x86_64": "amd64", "aarch64": "arm64"}
    found = next((name for name in ("windows", "linux", "darwin") if name in system), None)
    if arch not in arches or not found:
        raise SystemExit(f"pe-emu build: {triple} is not supported")
    return f"{found}-{arches[arch]}"


def host_directories(source, work, sysroot):
    home = Path.home()
    named = (("the source tree", source), ("the cargo home", cargo_home(source)),
             ("the rustup home", os.environ.get("RUSTUP_HOME") or home / ".rustup"),
             ("the sysroot", sysroot),
             ("the home directory", home), ("the build directory", work))
    found = []
    for label, path in named:
        for form in sorted({os.path.abspath(path), os.path.realpath(path)}):
            # A filesystem root is part of every path, and a directory with a virtual name is what the remaps write.
            if os.path.dirname(form) != form and form not in (SOURCE_NAME, CARGO_HOME_NAME):
                found.append((label, form))
    return found


def host_paths(data, directories):
    """Name the kinds of host path that `data` holds, without repeating any of them."""
    found = set()
    views = [("8-bit", data.decode("latin-1"))]
    views += [("UTF-16", data[start:].decode("utf-16-le", "replace")) for start in (0, 1)]
    for encoding, text in views:
        lowered = text.lower()
        for label, directory in directories:
            for form in (directory, directory.replace("\\", "/"), directory.replace("/", "\\")):
                if encoding == "8-bit":
                    form = form.encode().decode("latin-1")
                if form.lower() in lowered:
                    found.add(f"{label} ({encoding})")
        if any(re.search(pattern, text, re.IGNORECASE) for pattern in USER_PATHS):
            found.add(f"a user directory ({encoding})")
    return sorted(found)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out-dir", type=Path, default=NATIVE)
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--verify", action="store_true",
                        help="check the paths and the sources of the dependencies, rebuild in an independent source "
                             "tree and compare SHA-256")
    parser.add_argument("--check-paths", action="store_true",
                        help="fail if the executable holds a path of this or another host")
    parser.add_argument("--test", action="store_true",
                        help="only run the tests of the crate, with the tools that a build uses")
    args = parser.parse_args()
    if args.test and (args.verify or args.check_paths):
        parser.error("--test makes no executable to check")
    shadow = HERE / ".cargo" / "config"
    if shadow.exists():
        raise SystemExit(f"pe-emu build: Cargo reads {shadow} in place of the config.toml next to it, remove it")
    pinned = channel, triple, _, sysroot = toolchain()
    if args.test:
        raise SystemExit(run_tests(channel, args.offline))
    out = args.out_dir.resolve() / platform_directory(triple)
    with tempfile.TemporaryDirectory(prefix="pe-emu-build-") as directory:
        work = Path(directory).resolve()
        second_source = work / "source copy"
        settings = foreign_settings(configurations(HERE, second_source)) if args.verify else []
        if settings:
            raise SystemExit("pe-emu build: the configuration of Cargo changes what is built, take these out of it to "
                             f"verify a build: {', '.join(settings)}")
        first = build(HERE, work / "first", pinned, args.offline)
        checksum = digest(first)
        if args.verify or args.check_paths:
            found = host_paths(first.read_bytes(), host_directories(HERE, work, sysroot))
            if found:
                raise SystemExit(f"pe-emu holds a path of the host: {', '.join(found)}")
            print("no host path in the executable")
        if args.verify:
            changed = changed_sources(HERE, cargo_home(HERE))
            if changed:
                raise SystemExit("pe-emu build: dependencies differ from the lockfile, remove them from the cargo home "
                                 f"and build again: {', '.join(changed[:5])}")
            print("the sources of the dependencies are those of the lockfile")
            second_source.mkdir()
            for name in SOURCES:
                copy = shutil.copytree if (HERE / name).is_dir() else shutil.copyfile
                copy(HERE / name, second_source / name)
            if digest(build(second_source, work / "second", pinned, args.offline)) != checksum:
                raise SystemExit("pe-emu builds differ between source trees")
            print("verified build in two source trees")
        out.mkdir(parents=True, exist_ok=True)
        shutil.copy2(first, out / first.name)
        (out / "pe-emu-THIRD-PARTY-NOTICES.txt").write_text(notices.render(HERE, channel, triple), encoding="utf-8",
                                                            newline="\n")
        print(f"{checksum}  {out / first.name}")


if __name__ == "__main__":
    main()
