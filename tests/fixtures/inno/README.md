# Inno Setup fixtures

**These files are not installers.** Each `*.trimmed.xz` is a trimmed copy of an installer that the
official Inno Setup compiler (ISCC) of one release built from `fixture.iss`. Only the offset table,
setup-0 and setup-1 are left and everything else is zeros, so a copy has neither the loader nor the
setup engine, doesn't run and can't install anything. They are not Inno Setup and not a
distribution of it.

They exist for the `OfficialBuilds` tests in `tests/test_inno_unpack.py`, which compare what
`inno-unpack` reports with the script and with the files it installs, so the tests don't depend on
the definitions of the tool.

## Files

- `fixture.iss`, the script. `make_fixtures.py` fills the settings between at signs, and leaves
  out the event attribute for 5.5, which doesn't know attributes. The `[Code]` section holds a DLL
  import whose name isn't ASCII, a break inside a case and a property set through a class import.
- `src/`, the files the script installs and its 1x1 wizard images, all written for these fixtures.
  `data.bin` holds 3000 bytes from `random.Random(20261206)`. `tool.exe` is a minimal PE header for
  i386 followed by code full of relative calls and jumps, which makes the compiler apply its call
  filter to it.
- `make_fixtures.py`, the generator. Neither the tests nor the CI run it.
- `manifest.json`, one entry per fixture with the release, the URL and SHA-256 of its installer,
  the SHA-256 of ISCC.exe and of the filled script, the version of the offset table, the size and
  SHA-256 of the installer as built, the SHA-256 of the trimmed copy and the regions kept.
- `*.trimmed.xz`, the trimmed copies, compressed with xz.
- `licenses/`, the licenses that apply to them, see the last section.

## Releases

There is one release for each Setup Data ID that an official compiler writes. 6.4.0 only appeared
in a prerelease, so it has no fixture. The 5.5 entry is the Unicode build, the only 5.x one that
`inno-unpack` reads. All of them use LZMA2 and solid compression unless a variant says otherwise.
The compression variants are not solid, and the encrypted ones use the password `fixture`.

| Release | Setup Data ID | Offset table | Variants |
|---|---|---|---|
| 5.5.8 | 5.5.7 (u) | 1 | |
| 6.0.5 | 6.0.0 | 1 | |
| 6.2.2 | 6.1.0 | 1 | |
| 6.3.3 | 6.3.0 | 1 | |
| 6.4.1 | 6.4.0.1 | 1 | |
| 6.4.2 | 6.4.2 | 1 | |
| 6.4.3 | 6.4.3 | 1 | Encryption=yes |
| 6.5.0 | 6.5.0 | 2 | |
| 6.5.4 | 6.5.2 | 2 | Encryption=yes, Encryption=full |
| 6.6.0 | 6.6.0 | 2 | |
| 6.6.1 | 6.6.1 | 2 | |
| 6.7.4 | 6.7.0 | 2 | |
| 7.0.0 preview 3 | 7.0.0.1 | 2 | |
| 7.0.2 | 7.0.0.3 | 2 | |
| 7.1.1 | 7.1.1 | 2 | zip, bzip, lzma, none, Encryption=yes, Encryption=full |

## How they are trimmed

A single-file installer is the loader program, with an offset table in it, followed by setup-1
(the file data), setup-0 (the setup header, the records and the compiled script) and the
compressed setup engine. `make_fixtures.py` keeps the offset table, setup-0 and setup-1 at their
offsets and writes zeros over everything else, so the copy has neither the loader nor the engine.
Every command of `inno-unpack` except `engine` reads only those parts.

The generator doesn't use `inno-unpack`. It finds the offset table by its ID and CRC, as
`TSetupLdrOffsetTable` of the official source defines it, and checks the regions against what the
compiler wrote on its own:

- setup-1 has to be the end of `setup-1.bin` from a build of the same script with
  `UseSetupLdr=no`. An encrypted build draws its own salt and nonce, so for those only the sizes
  can match.
- setup-0 has to start with the SetupID of the release.
- The size of the engine in the table has to be the size of the setup program of that build.

The official source it follows, from https://github.com/jrsoftware/issrc

| Tag | File | SHA-256 |
|---|---|---|
| is-5_5_8 | Projects/Struct.pas | 841eb4f6b25f04b1bd96b3656eb3cd37dda53d93996d7f66e8f64a20408b3c7b |
| is-6_4_3 | Projects/Src/Shared.Struct.pas | e8295953da41c0610b275c7f11cff1c4facf308a41ead0db2d36c43085a8c98b |
| is-6_5_0 | Projects/Src/Shared.Struct.pas | b84fb2332330fac6c527b14aeaf124a189abd26aa8dbfc2660cde80169b0fe1f |
| is-7_1_1 | Projects/Src/Shared.Struct.pas | 01d9fa3bffd14e1fd86d3e2b955dd09f6ceb93aeb12d110476b5797cc0148e58 |

Version 1 of the table, up to 6.4.3, is a packed record with the 12-byte ID and 32-bit fields for
the version, total size, engine offset, engine size, engine CRC, setup-0 offset, setup-1 offset and
the CRC of the fields before it. Version 2, from 6.5.0, makes the total size and the three offsets
64-bit and aligns the record with a padding field before the CRC, for 64 bytes in all.

## Origin

The installers of the compilers come from https://github.com/jrsoftware/issrc/releases and, for
5.5.8, from https://files.jrsoftware.org/is/5/. Their SHA-256 are pinned in `make_fixtures.py` and
repeated in `manifest.json`. Each release was installed silently in its own folder of a dedicated
Wine prefix, and the fixtures were built with Wine 11.23 on Linux.

The installer keeps the time of each file, so the generator gives the copies of `src/` a fixed
time and runs Wine in UTC. Building again with the same compilers gives the same bytes, except for
the encrypted variants, which draw a new salt and nonce each time.

To build them again, with Wine and network access the first time,

```sh
python3 tests/fixtures/inno/make_fixtures.py            # all of them
python3 tests/fixtures/inno/make_fixtures.py 7.1.1-zip  # only some
```

The downloads, the Wine prefix and the builds go to `INNO_FIXTURES_CACHE`, by default
`~/.cache/inno-fixtures`. A new release needs its URL, SHA-256 and SetupID in `RELEASES`.

## Licenses and notices

The copies hold what the compiler wrote from `fixture.iss` and `src/`, with the English messages of
`compiler:Default.isl` as in any installer, and the offset table that locates it. There is no source
code of Inno Setup or of any library here. Two copies also carry a program file of Inno Setup,
because with zip or bzip the compiler stores its decompressor in setup-0.

| Fixture | DLL in setup-0 | SHA-256 of the DLL | Built from |
|---|---|---|---|
| 7.1.1-zip | isunzlib.dll | 960df5e51ead0d15b7f594b02b2782217b9b4f3221dfda293413f94cd6c0d054 | zlib 1.3.2 |
| 7.1.1-bzip | isbunzip.dll | fee27b1837f741be1eb38f064fb298b79af2ee1d1423147955a032fdd3efdcf2 | bzip2 1.0.8 |

Both are the DLLs of Inno Setup 7.1.1 without changes, as the hashes in the `.issig` files of that
release confirm, built from https://github.com/jrsoftware/iscompress. They carry no copyright text,
and their Authenticode signature, with https://jrsoftware.org in it, stays in place.

The licenses that apply are copied without changes into `licenses/`.

| File | License | Copied from | SHA-256 |
|---|---|---|---|
| `inno-setup.txt` | Inno Setup License, for Inno Setup and its DLLs | `license.txt` of jrsoftware/issrc at is-7_1_1 | 2e5346868c2a18434489824e11d65c3031620f792fefc415d05f19cd441abf5c |
| `zlib.txt` | zlib License, for the zlib code in isunzlib.dll | `zlib/LICENSE` of jrsoftware/iscompress at 1482b564f698 | 18dbd37f0ab175c37877e9053ff870a7de2809a3e9b9673b2696aa5009264638 |
| `bzip2.txt` | bzip2 license, for the bzip2 code in isbunzip.dll | `bzlib/LICENSE` of jrsoftware/iscompress at df2a1b90479e | 9102b70091e84168c468d57dcca64ec1f60c76cefbc83b66e1754725b9dd90cf |

The files here are kept within those conditions.

- The Inno Setup License asks binary copies to keep the copyright notices and web addresses in
  place, which the unchanged DLLs do, and altered copies to be plainly marked as such, which this
  file, the names of the copies and `manifest.json` do. Nothing here claims to be Inno Setup.
- The zlib and bzip2 licenses ask source distributions to keep their notices, and there is no
  source here. Their texts are kept as acknowledgment, the code isn't presented as written here,
  and the names of the authors appear only to credit them.

Thanks to Jordan Russell and Martijn Laan for Inno Setup, to Jean-loup Gailly and Mark Adler for
zlib and to Julian Seward for bzip2.
