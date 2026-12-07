#!/usr/bin/env python3
"""Build the Inno Setup fixtures that tests/test_inno_unpack.py reads, with the official compilers.

Each fixture is fixture.iss compiled by the ISCC of one release under Wine. Only the offset table
of the loader, setup-0 and setup-1 keep their bytes, at their offsets. Everything else is set to
zero, which takes out the loader and the compressed setup engine, both code of Inno Setup, and the
result is compressed with xz. manifest.json records where each compiler came from and the SHA-256
of every input and output. README.md says why these files may be kept here.

It doesn't use bin/inno-unpack. The offset table is read as TSetupLdrOffsetTable of the official
source, and three checks tie the regions to what the compiler wrote on its own.

- The setup-1 region is the end of setup-1.bin from a build with UseSetupLdr=no, after its disk
  header. An encrypted build draws its own salt and nonce, so for those only the sizes can match.
- The setup-0 region starts with the SetupID of that release.
- The size of the engine in the table is the size of the setup program of that build.

Needs Wine and, the first time, network access. The downloads, the Wine prefix and the builds go to
INNO_FIXTURES_CACHE, by default ~/.cache/inno-fixtures. Run it as

    python3 tests/fixtures/inno/make_fixtures.py [fixture ...]
"""
import hashlib
import json
import lzma
import os
import re
import shutil
import struct
import subprocess
import sys
import urllib.request
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
CACHE = Path(os.environ.get("INNO_FIXTURES_CACHE", Path.home() / ".cache" / "inno-fixtures"))
PASSWORD = "fixture"
# The installer keeps the time of each file, in local time by default, so the copies get this time
# and Wine runs in UTC, which makes a new build of the same release give the same bytes.
FILE_TIME = 1796515200  # 2026-12-06 00:00:00 UTC

LOADER_ID = b"rDlPtS\xcd\xe6\xd7\x7b\x0b\x2a"
# TSetupLdrOffsetTable by version, from the official source in README.md. Version 1, up to 6.4.3,
# is a packed record with 32-bit fields. Version 2, from 6.5.0, has 64-bit offsets in a plain
# record that its ReservedPadding field aligns.
TABLES = {1: struct.Struct("<12sIIIIiIIi"), 2: struct.Struct("<12sIqqIiqqIi")}

GITHUB = "https://github.com/jrsoftware/issrc/releases/download"
# Release, installer, its SHA-256 and the SetupID that the official source of the release defines,
# with the " (u)" that the Unicode build of 5.5 adds.
RELEASES = {
    "5.5.8": ("https://files.jrsoftware.org/is/5/isetup-5.5.8-unicode.exe",
              "84ab1c4ce5ff3606c2e78ad0f06fd896528781df0ff31f059c60246eb1516355", "Inno Setup Setup Data (5.5.7) (u)"),
    "6.0.5": (f"{GITHUB}/is-6_0_5/innosetup-6.0.5.exe",
              "ae6823b523df87e9441789e51845434e4e0e70aac0b88afe80f94f20f4b98acb", "Inno Setup Setup Data (6.0.0)"),
    "6.2.2": (f"{GITHUB}/is-6_2_2/innosetup-6.2.2.exe",
              "8117d10d00a2ad33a1390978ea3872861c330e087914410a6377b22c4c5b8563", "Inno Setup Setup Data (6.1.0)"),
    "6.3.3": (f"{GITHUB}/is-6_3_3/innosetup-6.3.3.exe",
              "0bcb2a409dea17e305a27a6b09555cabe600e984f88570ab72575cd7e93c95e6", "Inno Setup Setup Data (6.3.0)"),
    "6.4.1": (f"{GITHUB}/is-6_4_1/innosetup-6.4.1.exe",
              "f41760e1f1ae15d2089bb6ab162e21720b92ae7506ed70667b39200063d68e34", "Inno Setup Setup Data (6.4.0.1)"),
    "6.4.2": (f"{GITHUB}/is-6_4_2/innosetup-6.4.2.exe",
              "238e2cf82c212a3879a050e02d787283c54bcb72d5cb6070830942de56627d5b", "Inno Setup Setup Data (6.4.2)"),
    "6.4.3": (f"{GITHUB}/is-6_4_3/innosetup-6.4.3.exe",
              "f3c42116542c4cc57263c5ba6c4feabfc49fe771f2f98a79d2f7628b8762723b", "Inno Setup Setup Data (6.4.3)"),
    "6.5.0": (f"{GITHUB}/is-6_5_0/innosetup-6.5.0.exe",
              "79b7a1063b3888bb8eceb44a8c28e90ccdaa22ac71f9272de1dac79b42941dbd", "Inno Setup Setup Data (6.5.0)"),
    "6.5.4": (f"{GITHUB}/is-6_5_4/innosetup-6.5.4.exe",
              "fa73bf47a4da250d185d07561c2bfda387e5e20db77e4570004cf6a133cc10b1", "Inno Setup Setup Data (6.5.2)"),
    "6.6.0": (f"{GITHUB}/is-6_6_0/innosetup-6.6.0.exe",
              "fa39687070ba17cf1c6a179f8671af73375254b63e97948e6b9532fc46302cec", "Inno Setup Setup Data (6.6.0)"),
    "6.6.1": (f"{GITHUB}/is-6_6_1/innosetup-6.6.1.exe",
              "d243ce440c02705530699554fb9612b9b2bd7a2a90629cdb7f41e66f5faeb91f", "Inno Setup Setup Data (6.6.1)"),
    "6.7.4": (f"{GITHUB}/is-6_7_4/innosetup-6.7.4.exe",
              "a549929319f9120716677c685535ca4671e4b937b5fdc87e2585f32d8eb30e8c", "Inno Setup Setup Data (6.7.0)"),
    "7.0.0-preview-3": (f"{GITHUB}/is-7_0_0_2/innosetup-7.0.0-preview-3-x86.exe",
                        "ef86dda2aaa14a55dd90f093a6384fdcac82ff964f5c16ad893775228338f166", "Inno Setup Setup Data (7.0.0.1)"),
    "7.0.2": (f"{GITHUB}/is-7_0_2/innosetup-7.0.2-x86.exe",
              "2b8734490a83f1ed074022b85d46c5ce9c3e2fbe9b63a45c28a74b478ac3a94f", "Inno Setup Setup Data (7.0.0.3)"),
    "7.1.1": (f"{GITHUB}/is-7_1_1/innosetup-7.1.1-x86.exe",
              "03446e46f5da932e408881168c01afc59cc667cb5bc927d839c5526ace5cc0d3", "Inno Setup Setup Data (7.1.1)"),
}

# Variants of the script, as the [Setup] settings they change.
BASE = {"compression": "lzma2", "solid": "yes", "encryption": None}
VARIANTS = {
    "base": {},
    "zip": {"compression": "zip", "solid": "no"},
    "bzip": {"compression": "bzip", "solid": "no"},
    "lzma": {"compression": "lzma", "solid": "no"},
    "none": {"compression": "none", "solid": "no"},
    "encrypted": {"encryption": "yes"},
    "encrypted-full": {"encryption": "full"},
}
FIXTURES = [(release, "base") for release in RELEASES] + [
    ("7.1.1", "zip"), ("7.1.1", "bzip"), ("7.1.1", "lzma"), ("7.1.1", "none"),
    ("6.4.3", "encrypted"), ("6.5.4", "encrypted"), ("6.5.4", "encrypted-full"), ("7.1.1", "encrypted"),
    ("7.1.1", "encrypted-full"),
]


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def wine(*args, cwd=None):
    env = dict(os.environ, WINEPREFIX=str(CACHE / "wine"), WINEDEBUG="-all", TZ="UTC")
    return subprocess.run(["wine", *args], cwd=cwd, env=env, capture_output=True, text=True, errors="replace")


def installer(release):
    """The downloaded installer of the release, checked against its SHA-256."""
    url, digest, _ = RELEASES[release]
    path = CACHE / "downloads" / url.rsplit("/", 1)[1]
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url) as response:
            path.write_bytes(response.read())
    if sha256(path.read_bytes()) != digest:
        sys.exit(f"{path}: SHA-256 differs from the one this script pins")
    return path


def compiler(release):
    """The ISCC.exe of the release in the Wine prefix, installed silently the first time."""
    folder = "C:\\IS-" + release
    iscc = CACHE / "wine" / "drive_c" / ("IS-" + release) / "ISCC.exe"
    if not iscc.exists():
        result = wine(str(installer(release)), "/VERYSILENT", "/SUPPRESSMSGBOXES", "/NORESTART", "/SP-", f"/DIR={folder}")
        if not iscc.exists():
            sys.exit(f"{release}: ISCC.exe missing after the installer ({result.returncode})")
    return folder + "\\ISCC.exe", iscc


def script(release, settings, setupldr, output):
    lines = {"PROGRAMS": "{pf}" if release.startswith("5.") else "{autopf}", "OUTPUT": output,
             "SETUPLDR": setupldr, "COMPRESSION": settings["compression"], "SOLID": settings["solid"],
             "ENCRYPTION": f"Encryption={settings['encryption']}\nPassword={PASSWORD}" if settings["encryption"] else "",
             "EVENT": "" if release.startswith("5.") else "<event('InitializeWizard')>"}
    text = (HERE / "fixture.iss").read_text(encoding="utf-8")
    return re.sub(r"@([A-Z]+)@", lambda m: lines[m.group(1)], text)


def build(release, variant):
    """Compile the script both ways and return the single installer, setup-1.bin and the setup
    program of the build without the loader, with the script."""
    settings = dict(BASE, **VARIANTS[variant])
    work = CACHE / "work" / f"{release}-{variant}"
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(HERE / "src", work / "src")
    for path in (work / "src").iterdir():
        os.utime(path, (FILE_TIME, FILE_TIME))
    iscc, _ = compiler(release)
    texts = {}
    for setupldr in ("yes", "no"):
        texts[setupldr] = script(release, settings, setupldr, "out-" + setupldr)
        (work / f"fixture-{setupldr}.iss").write_text(texts[setupldr], encoding="utf-8")
        result = wine(iscc, "/Q", f"fixture-{setupldr}.iss", cwd=work)
        if result.returncode:
            sys.exit(f"{release} {variant}: ISCC failed\n{result.stdout}{result.stderr}")
    single = (work / "out-yes" / "demo.exe").read_bytes()
    setup1 = (work / "out-no" / "demo-1.bin").read_bytes()
    engine = (work / "out-no" / "demo.exe").read_bytes()
    return settings, texts["yes"], single, setup1, engine


def offset_table(data):
    """(position, version, total size, engine offset, engine size, setup-0 offset, setup-1 offset)
    of the only offset table with a valid CRC."""
    found = []
    for match in re.finditer(re.escape(LOADER_ID), data):
        pos = match.start()
        if pos + 16 > len(data):
            continue
        version = struct.unpack_from("<I", data, pos + 12)[0]
        layout = TABLES.get(version)
        if layout is None or pos + layout.size > len(data):
            continue
        fields = layout.unpack_from(data, pos)
        if zlib.crc32(data[pos:pos + layout.size - 4]) == fields[-1] & 0xFFFFFFFF:
            total, engine_offset, engine_size, _, offset0, offset1 = fields[2:8]
            found.append((pos, version, total, engine_offset, engine_size, offset0, offset1))
    if len(found) != 1:
        raise ValueError(f"{len(found)} offset tables with a valid CRC")
    return found[0]


def trim(release, single, setup1, engine, disk_header=None):
    """The installer with only the offset table, setup-0 and setup-1, and the regions kept. With
    disk_header, the size of the disk header of setup-1.bin, only the sizes of setup-1 are compared."""
    pos, version, total, engine_offset, engine_size, offset0, offset1 = offset_table(single)
    if total != len(single):
        raise ValueError(f"table says {total} bytes, the file has {len(single)}")
    if engine_size != len(engine):
        raise ValueError(f"table says the engine has {engine_size} bytes, the build without the loader {len(engine)}")
    starts = sorted({engine_offset, offset0, offset1, total})
    end = {start: next(s for s in starts if s > start) for start in starts[:-1]}
    data1 = single[offset1:end[offset1]]
    same = len(setup1) - len(data1) == disk_header if disk_header is not None else setup1.endswith(data1)
    if not same or not setup1.startswith(b"idsk"):
        raise ValueError("setup-1 differs from setup-1.bin of the build without the loader")
    setup_id = RELEASES[release][2].encode()
    if not single[offset0:].startswith(setup_id):
        raise ValueError(f"setup-0 doesn't start with {setup_id!r}")
    table_size = TABLES[version].size
    kept = [(pos, pos + table_size, "offset table"), (offset0, end[offset0], "setup-0"), (offset1, end[offset1], "setup-1")]
    trimmed = bytearray(len(single))
    for start, stop, _ in kept:
        trimmed[start:stop] = single[start:stop]
    return bytes(trimmed), version, kept, len(setup1) - len(data1)


NOTICE = ("Trimmed copies of installers that the official Inno Setup compilers built, for tests. "
          "They keep only the offset table, setup-0 and setup-1, they don't run and they aren't "
          "Inno Setup. README.md says what they hold and which licenses apply.")


def main(names):
    manifest_path = HERE / "manifest.json"
    manifest = json.loads(manifest_path.read_text())["fixtures"] if manifest_path.exists() else {}
    for release, variant in FIXTURES:
        name = f"{release}-{variant}"
        if names and name not in names:
            continue
        settings, text, single, setup1, engine = build(release, variant)
        base = manifest.get(f"{release}-base")
        if settings["encryption"] and not base:
            sys.exit(f"{name}: build {release}-base first, for the size of the disk header")
        trimmed, version, kept, disk_header = trim(release, single, setup1, engine,
                                                   base["setup1_disk_header"] if settings["encryption"] else None)
        out = f"{name}.trimmed.xz"
        (HERE / out).write_bytes(lzma.compress(trimmed, preset=9 | lzma.PRESET_EXTREME))
        _, iscc = compiler(release)
        url, digest, setup_id = RELEASES[release]
        manifest[name] = {
            "file": out, "release": release, "variant": variant, "setup_id": setup_id,
            "compression": settings["compression"], "solid": settings["solid"] == "yes",
            "encryption": settings["encryption"] or "no", "password": PASSWORD if settings["encryption"] else None,
            "installer": {"url": url, "sha256": digest}, "iscc_sha256": sha256(iscc.read_bytes()),
            "script_sha256": sha256(text.encode("utf-8")), "offset_table_version": version,
            "built": {"size": len(single), "sha256": sha256(single)},
            "trimmed": {"sha256": sha256(trimmed), "xz_size": (HERE / out).stat().st_size},
            "kept": [[start, stop, what] for start, stop, what in kept], "setup1_disk_header": disk_header,
        }
        print(f"{name}: {len(single)} bytes, kept {sum(b - a for a, b, _ in kept)}, xz {(HERE / out).stat().st_size}")
        manifest_path.write_text(json.dumps({"notice": NOTICE, "fixtures": manifest}, indent=1, sort_keys=True) + "\n")


if __name__ == "__main__":
    main(set(sys.argv[1:]))
