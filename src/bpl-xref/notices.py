"""Write THIRD-PARTY-NOTICES from the sources of the crates that Cargo.lock pins."""

import json
from pathlib import Path
import re
import subprocess
import tomllib

HERE = Path(__file__).resolve().parent
NOTICES = HERE / "THIRD-PARTY-NOTICES"
RULE = "-" * 72
# Files whose name suggests license terms or credits, other than Rust sources, and the ones known at the root of a
# crate. LICENSE-MIT is reproduced. The other three are taken to state the other licenses of the crate.
LEGAL_NAMES = ("LICENSE", "LICENCE", "COPYING", "COPYRIGHT", "NOTICE", "UNLICENSE")
KNOWN_FILES = {"LICENSE-MIT", "LICENSE-APACHE", "COPYING", "UNLICENSE"}

# For a crate that declares MIT and ships no license file.
MIT = """Permission is hereby granted, free of charge, to any person obtaining
a copy of this software and associated documentation files (the
"Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to
permit persons to whom the Software is furnished to do so, subject to
the following conditions:

The above copyright notice and this permission notice shall be
included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.
IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY
CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT,
TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE
SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
"""

# The license of the data behind src/unicode_printable.rs.
UNICODE = """UNICODE LICENSE V3

COPYRIGHT AND PERMISSION NOTICE

Copyright © 1991-2024 Unicode, Inc.

NOTICE TO USER: Carefully read the following legal agreement. BY
DOWNLOADING, INSTALLING, COPYING OR OTHERWISE USING DATA FILES, AND/OR
SOFTWARE, YOU UNEQUIVOCALLY ACCEPT, AND AGREE TO BE BOUND BY, ALL OF THE
TERMS AND CONDITIONS OF THIS AGREEMENT. IF YOU DO NOT AGREE, DO NOT
DOWNLOAD, INSTALL, COPY, DISTRIBUTE OR USE THE DATA FILES OR SOFTWARE.

Permission is hereby granted, free of charge, to any person obtaining a
copy of data files and any associated documentation (the "Data Files") or
software and any associated documentation (the "Software") to deal in the
Data Files or Software without restriction, including without limitation
the rights to use, copy, modify, merge, publish, distribute, and/or sell
copies of the Data Files or Software, and to permit persons to whom the
Data Files or Software are furnished to do so, provided that either (a)
this copyright and permission notice appear with all copies of the Data
Files or Software, or (b) this copyright and permission notice appear in
associated Documentation.

THE DATA FILES AND SOFTWARE ARE PROVIDED "AS IS", WITHOUT WARRANTY OF ANY
KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT OF
THIRD PARTY RIGHTS.

IN NO EVENT SHALL THE COPYRIGHT HOLDER OR HOLDERS INCLUDED IN THIS NOTICE
BE LIABLE FOR ANY CLAIM, OR ANY SPECIAL INDIRECT OR CONSEQUENTIAL DAMAGES,
OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS,
WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION,
ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THE DATA
FILES OR SOFTWARE.

Except as contained in this notice, the name of a copyright holder shall
not be used in advertising or otherwise to promote the sale, use or other
dealings in these Data Files or Software without prior written
authorization of the copyright holder.
"""


def locked_crates(offline):
    """Yield name, version, source directory and license of each dependency in Cargo.lock."""
    channel = tomllib.loads((HERE / "rust-toolchain.toml").read_text(encoding="utf-8"))["toolchain"]["channel"]
    command = ["cargo", f"+{channel}", "metadata", "--format-version", "1", "--locked"]
    if offline:
        command.append("--offline")
    metadata = json.loads(subprocess.check_output(command, cwd=HERE))
    known = {(package["name"], package["version"]): package for package in metadata["packages"]}
    lock = tomllib.loads((HERE / "Cargo.lock").read_text(encoding="utf-8"))["package"]
    for entry in sorted(lock, key=lambda entry: (entry["name"], entry["version"])):
        package = known[entry["name"], entry["version"]]
        if package["id"] not in metadata["workspace_members"]:
            yield entry["name"], entry["version"], Path(package["manifest_path"]).parent, package["license"]


def legal_files(directory):
    return sorted(path.relative_to(directory).as_posix() for path in directory.rglob("*")
                  if path.is_file() and path.name.upper().startswith(LEGAL_NAMES) and path.suffix != ".rs")


def section(name, version, directory, license):
    """Return the notice of one crate, taken under the MIT license."""
    if "MIT" not in re.split(r"\s+OR\s+|/", license or ""):
        raise SystemExit(f"{name} {version} is not offered under the MIT license, notices.py cannot write its notice")
    legal = legal_files(directory)
    unknown = [path for path in legal if path not in KNOWN_FILES]
    if unknown:
        raise SystemExit(f"{name} {version} ships {', '.join(unknown)}, which notices.py does not reproduce")
    copyrights = set()
    for path in directory.glob("src/**/*.rs"):
        copyrights.update(re.findall(r"^//[/!]? *(Copyright .*?) *$", path.read_text(encoding="utf-8"), re.MULTILINE))
    shipped = directory / "LICENSE-MIT"
    if shipped.is_file():
        text = shipped.read_text(encoding="utf-8").strip() + "\n"
    elif copyrights and not legal:
        text = MIT
    else:
        raise SystemExit(f"{name} {version} has no LICENSE-MIT, notices.py cannot write its notice")
    header = f"{name} {version}\nOffered under {license}, included here under MIT.\n\n"
    return header + "".join(f"{line}\n" for line in sorted(copyrights)) + ("\n" if copyrights else "") + text


def unicode_section():
    table = (HERE / "src" / "unicode_printable.rs").read_text(encoding="utf-8")
    version = re.search(r"version (\d+\.\d+\.\d+)", table)[1]
    return (f"Unicode Character Database {version}\n"
            "The table in src/unicode_printable.rs is derived from it.\n\n" + UNICODE)


def render(offline=False):
    intro = ("Third-party notices of bpl-xref\n\n"
             "The bpl-xref executables include the crates below, at the versions in Cargo.lock,\n"
             "and data from the Unicode Character Database. notices.py writes this file. The notices\n"
             "of the Rust standard library and of the C runtime linked into the executables are not\n"
             "in it.\n")
    sections = [section(*crate) for crate in locked_crates(offline)] + [unicode_section()]
    return "".join([intro] + [f"\n{RULE}\n\n{text}" for text in sections])


if __name__ == "__main__":
    NOTICES.write_text(render(), encoding="utf-8", newline="\n")
