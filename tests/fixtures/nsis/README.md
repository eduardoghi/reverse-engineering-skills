# NSIS fixtures

**These files are not installers.** Each `*.trimmed.xz` is a trimmed copy of an installer that an
official NSIS compiler built from `fixture.nsi`. Everything before the first header is zeros, so a
copy has no stub, the program that runs an installer, doesn't run and holds no NSIS code. They are
not NSIS and not a distribution of it.

They exist for the `OfficialBuilds` tests in `tests/test_nsis_script.py`, which compare what
`nsis-script` prints with what each line of `fixture.nsi` asks for, so the tests don't depend on
the tables of the tool.

## Files

- `fixture.nsi`, the script. `make_fixtures.py` compiles it once for each fixture with `/D`
  defines, which pick the compression, ANSI or Unicode, and whether the instructions that NSIS 3.0
  doesn't have are added.
- `src/`, the files the script installs and its 16x16 icons, all written for these fixtures.
  `data.bin` holds 512 bytes from `random.Random(20261206)`. The icons replace the ones of NSIS, so
  no NSIS artwork ends up in the data of the uninstaller.
- `make_fixtures.py`, the generator. Neither the tests nor the CI run it.
- `manifest.json`, one entry per fixture with the release, the variant and its defines, the
  compiler, the URL and SHA-256 of the official zip and source, the SHA-256 of the script, the size
  and SHA-256 of the installer as built, the offset of its first header and the SHA-256 of the
  trimmed copy.
- `licenses/`, `COPYING` of the official zips of 3.13 and 3.0, without changes. They differ only in
  the year of the copyright line.
- `*.trimmed.xz`, the trimmed copies, compressed with xz.

## Fixtures

| Fixture | Compression | Read by `nsis-script` |
|---|---|---|
| 3.13-zlib, 3.13-zlib-solid | zlib, solid or not | yes |
| 3.13-lzma, 3.13-lzma-solid | LZMA, solid or not | yes |
| 3.13-stored | none | yes |
| 3.13-bzip2, 3.13-bzip2-solid | bzip2, solid or not | refused as bzip2 |
| 3.13-ansi | LZMA, solid, ANSI | refused as ANSI |
| 3.0-lzma-solid | LZMA, solid | yes |

The script loads English and Brazilian Portuguese, and passes language strings as whole parameters,
one with a different text in each language. It also has pairs of instructions that differ only in
an empty parameter or an option, such as `ExecShell "" file` and `RMDir` without `/r`.

The 3.13 fixtures add `GetKnownFolderPath`, `GetWinVer`, `WriteRegMultiStr`, `WriteRegNone` and
root keys forced to a registry view, which NSIS 3.0 doesn't have. The ANSI fixture leaves out the
Unicode texts and the UTF-16 file instructions.

All of them come from the standard distribution, built without `NSIS_CONFIG_LOG`. The logging
distribution numbers the opcodes from 63 on one higher, which `nsis-script` tells from a text in the
code of the installer.

## How they are built and trimmed

NSIS 3.13 is compiled with a `makensis` built here from the official source, with the stubs,
headers and language files of the official zip. This is the way "Building on POSIX" in the
documentation of NSIS describes, which also says that the zipped releases are built with the
default options, and so without `NSIS_CONFIG_LOG`. Every 3.13
fixture is compiled again with the `makensis.exe` of that zip under Wine, and the two have to give
the same bytes. NSIS 3.0 is compiled with its official `makensis.exe` under Wine.

An installer is the stub, then the first header at a multiple of 512, the compressed script header
and the compressed data, and a CRC32 at the end. `make_fixtures.py` checks, without
`nsis-script`, that the first signature is the first header of the installer and not the one the
uninstaller keeps further on, that it declares the size of everything after it and that the CRC32,
which NSIS computes over the file after its first 512 bytes, matches. Then it writes zeros over the
stub and keeps everything from the first header on.

The installer keeps the time of each file it extracts, in UTC, so the generator gives the copies of
`src/` a fixed time. Building again gives the same bytes.

To build them again, with a C++ compiler, the zlib headers, Wine and network access the first
time,

```sh
python3 tests/fixtures/nsis/make_fixtures.py            # all of them
python3 tests/fixtures/nsis/make_fixtures.py 3.13-zlib  # only some
```

The downloads, the build of `makensis`, SCons and the Wine prefix go to `NSIS_FIXTURES_CACHE`, by
default `~/.cache/nsis-fixtures`.

## Origin

The source and the zips come from https://sourceforge.net/projects/nsis/files/, whose RSS feed
publishes the MD5 of each file. The downloads matched it, and their SHA-256 are pinned in
`make_fixtures.py` and repeated in `manifest.json`.

| File | MD5 from the feed | SHA-256 |
|---|---|---|
| NSIS 3/3.13/nsis-3.13-src.tar.bz2 | 3f992d176c50fb653cf0230eed38cfea | a8ffe024602d46b6d766f9e1ce30c324ad2a24daeacd3efc2642d436a0c157ac |
| NSIS 3/3.13/nsis-3.13.zip | 530e3623c077cba879ed2ae6e13be362 | ba63dffc4410ee89193e1cb5a41989991bd77c61068da17e3156d136b7b0b3d8 |
| NSIS 3/3.0/nsis-3.0.zip | 61e21d6865e1d74d315e31d623924199 | 87b1d36765bb2f6e0fe531fdd8c9282b28e86b88d1f6b61842777bb791955372 |

## Licenses

NSIS is licensed as `licenses/` describes. Its source code, plug-ins, documentation, examples,
header files and graphics are under the zlib/libpng license, except for the compression modules,
whose zlib, bzip2 and LZMA modules are under the zlib/libpng license, the bzip2 license and the
Common Public License 1.0. The stub holds the decompressor of its module, so a whole installer
would carry code under those licenses, with the conditions the Common Public License sets for
copies in object code. The trimmed copies leave the stub out.

What they keep is what `makensis` wrote from `fixture.nsi` and `src/`, with the English language
strings and the branding text of NSIS that every installer holds, under the zlib/libpng license.
That license asks that the origin isn't misrepresented and that altered versions are plainly marked
as such, which this file and `manifest.json` do. Thanks to Nullsoft and the contributors of NSIS.
