"""Build the development executables using the pinned toolchain and lockfile."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
BINARIES = ("bpl-pe-inspect", "bpl-xref")


def executable(name):
    return f"{name}.exe" if os.name == "nt" else name


def build(source, target, offline):
    channel = tomllib.loads((source / "rust-toolchain.toml").read_text(encoding="utf-8"))["toolchain"]["channel"]
    env = dict(os.environ)
    env.pop("RUSTFLAGS", None)
    env["CARGO_ENCODED_RUSTFLAGS"] = f"--remap-path-prefix={source}=/bpl-xref"
    env["CARGO_INCREMENTAL"] = "0"
    host = subprocess.check_output(["rustc", f"+{channel}", "-vV"], cwd=source, env=env, text=True)
    triple = next(line.split()[1] for line in host.splitlines() if line.startswith("host:"))
    mode = "--frozen" if offline else "--locked"
    command = ["cargo", f"+{channel}", "build", mode, "--release"]
    for name in BINARIES:
        command += ["--bin", name]
    command += ["--target", triple, "--target-dir", str(target)]
    subprocess.run(command, cwd=source, env=env, check=True)
    return {name: target / triple / "release" / executable(name) for name in BINARIES}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=HERE / "target" / "tools")
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--verify", action="store_true", help="rebuild in an independent source tree and compare SHA-256")
    args = parser.parse_args()
    out = args.out_dir.resolve()
    with tempfile.TemporaryDirectory(prefix="bpl-xref-build-") as directory:
        work = Path(directory).resolve()
        first = build(HERE, work / "first", args.offline)
        hashes = {name: digest(path) for name, path in first.items()}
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
