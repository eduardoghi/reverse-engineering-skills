#!/usr/bin/env python3
"""Write the THIRD-PARTY-NOTICES of the tools in Rust from the sources of the crates that they pin.

  python3 src/native/notices.py [TOOL ...] [--check] [--offline]

Every legal file of a crate is copied, except the texts of the other licenses when the crate offers the MIT one.
A crate that ships none is an error, and so is a file that can't be read. The text then goes in a file of the
tool, listed in its Cargo.toml with the title that it gets here, which for a crate is the name and the version:

  [package.metadata.native.notices]
  "some-crate 1.0.0" = "notices/some-crate.txt"

--check compares the file with what would be written, and writes nothing.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

import build

COMMON = build.ROOT / "src" / "native" / "common"
RULE = "\n" + "-" * 72 + "\n\n"
LEGAL_NAMES = ("LICENSE", "LICENCE", "COPYING", "COPYRIGHT", "NOTICE", "UNLICENSE")
# In the name of a file, the licenses that aren't needed beside MIT in `MIT OR ...`.
ALTERNATIVES = ("0BSD", "APACHE", "BOOST", "UNLICENSE", "ZLIB")


def crates(tool, offline):
    """The packages that the Linux and Windows executables of a tool can hold, as cargo describes them."""
    env = build.environment(offline)
    channel, _, _ = build.toolchain(tool.crate, env)
    command = ["cargo", channel, "metadata", "--format-version", "1", "--frozen" if offline else "--locked"]
    for system in ("linux", "windows"):
        if system in tool.systems:
            command += ["--filter-platform", build.rust_target(f"{system}-amd64")]
    metadata = json.loads(build.run(command, tool.crate, env, stdout=subprocess.PIPE))
    return sorted((package for package in metadata["packages"] if package["id"] not in metadata["workspace_members"]),
                  key=lambda package: (package["name"], package["version"]))


def legal_files(directory, license):
    names = sorted(path.relative_to(directory).as_posix() for path in directory.rglob("*")
                   if path.is_file() and path.suffix != ".rs"
                   and any(part.upper().startswith(LEGAL_NAMES) for part in path.relative_to(directory).parts))
    choice = re.split(r" OR |/", license or "")
    if "MIT" in choice and " AND " not in license and any("MIT" in name.upper() for name in names):
        names = [name for name in names if not any(other in name.upper() for other in ALTERNATIVES)]
    return names


def clean(path):
    try:
        text = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        build.fail(f"{path.name} of {path.parent.name} isn't UTF-8, so the notice has to be written by hand")
    return "\n".join(line.rstrip() for line in text.strip("\n").splitlines()) + "\n"


def sections(tool, packages):
    """The title and the texts of each notice. A text has the name of its file."""
    extra = {title: tool.crate / path for title, path in tool.settings.get("notices", {}).items()}
    for package in packages:
        title, directory = f"{package['name']} {package['version']}", Path(package["manifest_path"]).parent
        texts = [(name, clean(directory / name)) for name in legal_files(directory, package["license"])]
        if title in extra:
            path = extra.pop(title)
            texts.append((path.name, clean(path)))
        if not texts:
            build.fail(f"{title} ships no license file, so its text has to be in the notices table of {tool.name}")
        yield f"{title}\nOffered under {package['license'] or 'the terms below'}.", texts
    # The program that starts the tools holds none of the code that they share, with its table.
    if not tool.settings.get("starts"):
        version = re.search(r"Unicode (\d+\.\d+\.\d+)", (COMMON / "printable.rs").read_text(encoding="utf-8"))[1]
        yield (f"Unicode Character Database {version}\nThe table of printable characters is derived from it.",
               [("UNICODE-LICENSE", clean(COMMON / "UNICODE-LICENSE"))])
    for title, path in extra.items():
        yield title, [(path.name, clean(path))]


def render(tool, packages):
    systems = [system.capitalize() for system in ("linux", "windows") if system in tool.systems]
    noun, verb = ("executables", "include") if len(systems) > 1 else ("executable", "includes")
    found = list(sections(tool, packages))
    holds = f"{verb} what is below" if found else f"{verb} no crate"
    out = [f"Third-party notices of {tool.name}\n\n"
           f"The {' and '.join(systems)} {noun} of {tool.name} {holds}. src/native/notices.py\n"
           "writes this file. In a release, bin/native/release.json names it and the files with the notices\n"
           f"of the Rust standard library and of the C runtime linked into the {noun}.\n"]
    seen = {}
    for title, texts in found:
        out.append(f"{RULE}{title}\n")
        for name, text in texts:
            # Crates of one author often ship the same text, and only the line breaks may differ.
            words, here = " ".join(text.split()), f"{name} of {title.splitlines()[0]}"
            first = seen.setdefault(words, here)
            out.append(f"\n{name}\n\n{text}" if first == here else f"\n{name} is the same as {first}, above.\n")
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("tool", nargs="*")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--offline", action="store_true", help="download no crate and no toolchain")
    args = parser.parse_args()
    for tool in build.chosen(args.tool):
        path = tool.crate / "THIRD-PARTY-NOTICES"
        text = render(tool, crates(tool, args.offline))
        if not args.check:
            path.write_text(text, encoding="utf-8", newline="\n")
        elif not path.is_file() or path.read_text(encoding="utf-8") != text:
            build.fail(f"{path.name} of {tool.name} is out of date, run python3 src/native/notices.py {tool.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
