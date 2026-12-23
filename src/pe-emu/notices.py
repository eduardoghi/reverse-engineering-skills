"""Collect the licenses of what the pe-emu executable links, from the sources Cargo compiled it from.

build.py writes them next to the executable, which is not in the repository.
"""

import json
from pathlib import Path
import re
import subprocess

RULE = "-" * 72
LEGAL_NAMES = ("LICENSE", "LICENCE", "COPYING", "COPYRIGHT", "NOTICE", "UNLICENSE", "AUTHORS", "CREDITS")

INTRO = """Third-party notices of pe-emu

The source of pe-emu is under the MIT license. The executable links the Unicorn emulator, which is under the
GNU General Public License version 2, so the executable as a whole can only be distributed under that license,
together with the source of pe-emu and of the crates below. Many files of Unicorn come from QEMU and GLib and
carry notices of their own. The licenses that only the header of a compiled file has are copied from it, after the
license files of its crate.

The notices of the Rust standard library and of the C runtime are not in this file.
"""

# The sources of Unicorn that are compiled for x86, on Windows or Linux, and have a license in their header that its
# license files don't repeat. What is compiled is listed in its CMakeLists.txt, and the headers come in with it.
OWN_NOTICES = tuple(f"qemu/{name}" for name in """
    accel/tcg/tcg-all.c accel/tcg/tcg-runtime.c fpu/softfloat-specialize.inc.c fpu/softfloat.c hw/i386/x86.c
    include/fpu/softfloat-helpers.h include/fpu/softfloat-macros.h include/fpu/softfloat-types.h
    include/fpu/softfloat.h include/hw/i386/topology.h include/qemu/host-utils.h include/qemu/queue.h
    include/qemu/xxhash.h include/sysemu/os-win32.h include/tcg/tcg-mo.h include/tcg/tcg-op.h include/tcg/tcg-opc.h
    include/tcg/tcg.h softmmu/cpus.c softmmu/ioport.c softmmu/vl.c tcg/i386/tcg-target.h tcg/i386/tcg-target.inc.c
    tcg/i386/tcg-target.opc.h tcg/optimize.c tcg/tcg-ldst.inc.c tcg/tcg-op.c tcg/tcg-pool.inc.c tcg/tcg.c
    util/cutils.c util/getauxval.c util/host-utils.c util/osdep.c util/oslib-posix.c util/oslib-win32.c
    util/qemu-timer-common.c util/qemu-timer.c
""".split())
# Words of the MIT, BSD and SoftFloat licenses.
LICENSE = re.compile(r"Permission is hereby granted|Redistribution and use|Derivative works are acceptable")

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


def linked_crates(metadata):
    """Yield the packages of `cargo metadata` that the executable links, without build tools and tests."""
    packages = {package["id"]: package for package in metadata["packages"]}
    nodes = {node["id"]: node for node in metadata["resolve"]["nodes"]}
    root = metadata["resolve"]["root"]
    pending, seen = [root], {root}
    while pending:
        for dependency in nodes[pending.pop()]["deps"]:
            normal = any(kind["kind"] is None for kind in dependency["dep_kinds"])
            macro = any("proc-macro" in target["kind"] for target in packages[dependency["pkg"]]["targets"])
            if normal and not macro and dependency["pkg"] not in seen:
                seen.add(dependency["pkg"])
                pending.append(dependency["pkg"])
    return sorted((packages[id] for id in seen - {root}), key=lambda package: (package["name"], package["version"]))


def read(path):
    return path.read_text(encoding="utf-8", errors="replace").strip() + "\n"


def mit_notice(name, directory):
    shipped = [path for path in (directory / "LICENSE-MIT", directory / "LICENSE") if path.is_file()]
    if shipped:
        return read(shipped[0])
    copyrights = set()
    for path in directory.glob("src/**/*.rs"):
        copyrights.update(re.findall(r"^//[/!]? *(Copyright .*?) *$", read(path), re.MULTILINE))
    if not copyrights:
        raise SystemExit(f"{name} declares MIT and has neither a license file nor copyright lines")
    return "".join(f"{line}\n" for line in sorted(copyrights)) + "\n" + MIT


def entry(label, text, written):
    """A text under its label. `written` maps each text to where it already is."""
    part = f"[{label}]\n\n" + (f"The same text as {written[text]}.\n" if text in written else text)
    written.setdefault(text, label)
    return part


def gpl_notice(name, directory, written):
    """Every license and credits file of the crate."""
    files = [path for path in sorted(directory.rglob("*"))
             if path.is_file() and path.name.upper().startswith(LEGAL_NAMES)]
    return "\n".join(entry(f"{name}/{path.relative_to(directory).as_posix()}", read(path), written) for path in files)


def header_notices(name, directory, written):
    """The comments with a license in the files of OWN_NOTICES. One without any stops the build, since what Unicorn
    compiles, or what it says there, is not what the list was made from."""
    parts = []
    for source in OWN_NOTICES:
        path = directory / source
        comments = re.findall(r"/\*.*?\*/", read(path), re.DOTALL) if path.is_file() else []
        texts = [f"{comment}\n" for comment in comments if LICENSE.search(comment)]
        if not texts:
            raise SystemExit(f"{name}/{source} has no license in a comment, so list what Unicorn compiles again")
        parts += [entry(f"{name}/{source}", text, written) for text in texts]
    return "\n".join(parts)


def section(package, written):
    name, license = f"{package['name']} {package['version']}", package["license"] or ""
    directory = Path(package["manifest_path"]).parent
    if "MIT" in re.split(r"\s+OR\s+|/", license):
        text = mit_notice(name, directory)
    elif license == "GPL-2.0":
        text = gpl_notice(package["name"], directory, written)
        if package["name"] == "unicorn-engine-sys":
            text += "\n" + header_notices(package["name"], directory, written)
    else:
        raise SystemExit(f"{name} is under {license or 'no declared license'}, which needs a look before it is linked")
    return f"{name}\nUnder {license}. {package['repository']}\n\n{text}"


def render(source, channel, triple):
    command = ["cargo", f"+{channel}", "metadata", "--format-version", "1", "--frozen", "--filter-platform", triple]
    metadata = json.loads(subprocess.check_output(command, cwd=source))
    written = {}
    return INTRO + "".join(f"\n{RULE}\n\n{section(package, written)}" for package in linked_crates(metadata))
