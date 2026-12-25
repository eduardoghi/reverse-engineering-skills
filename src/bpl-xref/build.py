"""Build the development executables using the pinned toolchain and lockfile."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
BINARIES = ("bpl-pe-inspect", "bpl-xref")
# What the executables say instead of the source tree and of the cargo home.
SOURCE_NAME, CARGO_HOME_NAME = "/bpl-xref", "/cargo"

# Shapes of a path under some user's account. They name no user, so they also find another host's.
USER_PATHS = (
    r"[/\\](?:home|Users)[/\\]+[^/\\\x00-\x20]",
    r"[/\\]\.(?:cargo|rustup)[/\\]",
)


def executable(name):
    return f"{name}.exe" if os.name == "nt" else name


def toolchain(source, env):
    """Return the pinned channel, the host triple, the commit of its rustc and its sysroot."""
    channel = tomllib.loads((source / "rust-toolchain.toml").read_text(encoding="utf-8"))["toolchain"]["channel"]

    def rustc(*arguments):
        command = ["rustc", f"+{channel}", *arguments]
        return subprocess.check_output(command, cwd=source, env=env, encoding="utf-8")

    version = dict(line.split(": ", 1) for line in rustc("-vV").splitlines() if ": " in line)
    return channel, version["host"], version["commit-hash"], Path(rustc("--print", "sysroot").rstrip("\r\n"))


def cargo_home(source):
    configured = os.environ.get("CARGO_HOME")
    return Path(os.path.abspath(source / configured if configured else Path.home() / ".cargo"))


def remap_flags(source, home, sysroot, commit):
    # With the rust-src component, rustc names the standard library by its sources under the sysroot. Without it,
    # by the virtual name below, which is what both give here.
    library = sysroot / "lib" / "rustlib" / "src" / "rust"
    # rustc applies the last prefix that matches, so a directory inside another one comes after it.
    prefixes = sorted([(str(home), CARGO_HOME_NAME), (str(source), SOURCE_NAME), (str(library), f"/rustc/{commit}")],
                      key=lambda pair: len(pair[0]))
    return [f"--remap-path-prefix={directory}={name}" for directory, name in prefixes]


def build(source, target, offline):
    env = dict(os.environ)
    env.pop("RUSTFLAGS", None)
    env["CARGO_INCREMENTAL"] = "0"
    channel, triple, commit, sysroot = toolchain(source, env)
    # This variable wins over RUSTFLAGS and over every config file, so no flag of the machine reaches rustc.
    env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join(remap_flags(source, cargo_home(source), sysroot, commit))
    mode = "--frozen" if offline else "--locked"
    command = ["cargo", f"+{channel}", "build", mode, "--release"]
    for name in BINARIES:
        command += ["--bin", name]
    command += ["--target", triple, "--target-dir", str(target)]
    subprocess.run(command, cwd=source, env=env, check=True)
    return {name: target / triple / "release" / executable(name) for name in BINARIES}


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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=HERE / "target" / "tools")
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--verify", action="store_true",
                        help="check the paths, rebuild in an independent source tree and compare SHA-256")
    parser.add_argument("--check-paths", action="store_true",
                        help="fail if an executable holds a path of this or another host")
    args = parser.parse_args()
    out = args.out_dir.resolve()
    with tempfile.TemporaryDirectory(prefix="bpl-xref-build-") as directory:
        work = Path(directory).resolve()
        first = build(HERE, work / "first", args.offline)
        hashes = {name: digest(path) for name, path in first.items()}
        if args.verify or args.check_paths:
            sysroot = toolchain(HERE, dict(os.environ))[3]
            directories = host_directories(HERE, work, sysroot)
            for name, path in first.items():
                found = host_paths(path.read_bytes(), directories)
                if found:
                    raise SystemExit(f"{name} holds a path of the host: {', '.join(found)}")
            print("no host path in the executables")
        if args.verify:
            second_source = work / "source copy"
            shutil.copytree(HERE / "src", second_source / "src")
            for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
                shutil.copyfile(HERE / name, second_source / name)
            second = build(second_source, work / "second", args.offline)
            if any(digest(second[name]) != hashes[name] for name in BINARIES):
                raise SystemExit("bpl-xref builds differ between source trees")
            print("verified build in two source trees")
        out.mkdir(parents=True, exist_ok=True)
        for name in BINARIES:
            destination = out / executable(name)
            shutil.copy2(first[name], destination)
            print(f"{hashes[name]}  {destination}")


if __name__ == "__main__":
    main()
