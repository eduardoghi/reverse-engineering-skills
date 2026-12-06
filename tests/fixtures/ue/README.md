# Unreal Engine fixtures

`.locres` files and saves copied without changes from two public repositories, for the
`FixtureManifest`, `EngineLocres` and `GvasSaves` tests in `tests/test_ue_data.py`. The values
those tests expect come from the same repositories and not from the tools. For a `.locres` they
come from the `.archive` of the same commit, and for a save from the tests of gvas and gvas2json.

## Files

- `locres/ue4.27/` and `locres/ue5.1/`, 16 `.locres` files, each next to the `.archive` of the
  same commit.
- `saves/Slot1.sav` and `saves/regression_01.bin`.
- `licenses/`, the `LICENSE` of each source at each commit these files come from, and the current
  one of LocalizationTutorial.
- `manifest.json`, the source, commit, path and SHA-256 of every file, the engine version of each
  `.locres` and the licenses that apply to it.
- `fetch_fixtures.py`, which fetches every file again from its commit and checks its SHA-256, or
  with `--check` only checks the files here. Neither the tests nor the CI run it.

The files keep the bytes of their commits, so `.gitattributes` turns off line end conversion for
them, and `FixtureManifest` checks every SHA-256.

## LocalizationTutorial

https://github.com/Soskat/LocalizationTutorial, by Katarzyna Sosnowska, a sample project for the
localization system of Unreal.

What the repository shows:

- `locres/ue4.27` comes from commit 058b3cb (2022-02-12), whose `.uproject` has
  `"EngineAssociation": "4.27"`. These files were added in 8d7ecd3 (2022-01-30), `MainGame`
  changed in 058b3cb, and all of them were removed in aa94375.
- `locres/ue5.1` comes from commit aa94375 (2023-01-01, "Updated project to 5.1 engine
  version"), whose `.uproject` has `"EngineAssociation": "5.1"`. They are unchanged up to the
  current commit, 3f98c34.
- At both commits the localization configuration of the project compiles each `.locres` with the
  `GenerateTextLocalizationResource` commandlet from the `.archive` of its culture. At aa94375 it
  also says the Localization Dashboard of the editor generated it.
- Every `.locres` holds exactly the entries of its `.archive` that have a translation.

What is inferred is that each `.locres` was compiled by the engine version of the association at
its commit. A `.locres` doesn't record the version that wrote it.

The `LICENSE` at each commit involved:

| Commit | `LICENSE` | Copy |
|---|---|---|
| 8d7ecd3 (2022-01-30) | none, it was added on 2022-02-08 | |
| 058b3cb (2022-02-12) | MIT, Copyright (c) 2022 LocalizationTutorial | `licenses/LocalizationTutorial-058b3cb.txt` |
| aa94375 (2023-01-01) | MIT, Copyright (c) 2022 Katarzyna 'K8' Sosnowska | `licenses/LocalizationTutorial-aa94375.txt` |
| 3f98c34 (2023-03-01, current) | the MIT and Apache 2.0 texts, Copyright (C) 2023 Katarzyna 'K8' Sosnowska, without saying how they combine, while the README says MIT | `licenses/LocalizationTutorial-3f98c34.txt` |

The files are taken from commits whose `LICENSE` is MIT, and the current one adds Apache 2.0.
Both are met here, since the files are unchanged and the texts of those commits and of the
current one are kept in `licenses/`.

## gvas

https://github.com/localcc/gvas, a Rust library for GVAS files. Both saves are fetched from commit
ba44fe7 (2026-07-03), whose `LICENSE` is the MIT license of localcc that was added in 43897e7
(2022-11-11) and hasn't changed since (`licenses/gvas-ba44fe7.txt`).

What the repository and the files show:

- `Slot1.sav` was added by localcc in be364a7 (2022-04-24) and last changed the same day in
  6478abf, before the repository had a `LICENSE`. It has been distributed under the MIT license of
  the same author since 43897e7. Its header gives UE 4.27.2, changelist 18319896, and the class
  `/Script/UE4SaveFile.TestSaveGame`.
- `regression_01.bin` was added by localcc in a9686f9 (2022-11-12), with a fix to how gvas writes
  Guid structs, and is unchanged since. Its header gives UE 4.23.1, changelist 9631420, and the
  class `/Script/SaveTest.TestSaveGame`. https://github.com/scottanderson/gvas2json keeps the same
  bytes as `resources/test/sample1.sav`.
- The expected values are in `tests/common/slot1.rs` of gvas and in `resources/test/sample1.json`
  of gvas2json at commit 8195d91.

What is inferred, since neither repository says how the saves were made, is that the maintainer
made them in test projects with engine builds distributed by Epic. The class names and the values
chosen (the limits of each number type, "Hello world") point that way, the DateTime in `Slot1.sav`
falls on the day of its commit, and users of the distributed 4.27.2 report the same build string,
4.27.2-18319896, on Epic's forum.

## Coverage

- `.locres` version 3 from the commits where the project used UE 4.27 and 5.1, with an empty
  namespace, texts in UTF-16 and a text that two entries share. Versions 0 to 2 are only in the
  tests that build their files.
- GVAS save version 2 whose headers give UE 4.23.1 and 4.27.2. UE5 saves, the property tags of 5.4
  and newer and compressed saves are only in the tests that build their files.
