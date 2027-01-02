//! A tool written in Rust has a shell script in bin/, whose last line calls `launch` of src/native/launch.sh. The
//! script isn't run. The last line says the default backend, and this follows the rules of launch.sh as far as they
//! apply to Windows.

use std::ffi::OsStr;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Backend {
    Rust,
    Python,
    /// Python when there is no executable and none is expected. Only a launcher can say it.
    RustOrPython,
}

/// The variable in which the caller asks for a backend of `tool`.
fn variable(tool: &str) -> String {
    format!("{}_BACKEND", tool.to_ascii_uppercase().replace('-', "_"))
}

/// The default backend of the launcher `script` of `tool`. None when its last line isn't the one of that launcher.
fn default_of(script: &[u8], tool: &str) -> Option<Backend> {
    let last = script
        .trim_ascii_end()
        .rsplit(|&byte| byte == b'\n')
        .next()?;
    let variable = variable(tool);
    [
        ("rust", Backend::Rust),
        ("python", Backend::Python),
        ("rust-or-python", Backend::RustOrPython),
    ]
    .into_iter()
    .find(|(word, _)| {
        last == format!("launch {tool} {word} \"${{{variable}-}}\" \"$@\"").as_bytes()
    })
    .map(|(_, backend)| backend)
}

/// The backend to use when the caller asks for `asked`. None when that is no backend.
fn backend(asked: &OsStr, default: Backend) -> Option<Backend> {
    match asked.to_str()? {
        "" => Some(default),
        "rust" => Some(Backend::Rust),
        "python" => Some(Backend::Python),
        _ => None,
    }
}

/// The systems of a tool that doesn't run on Windows, as the `systems` line of its Cargo.toml names them.
fn other_systems(manifest: &str) -> Option<String> {
    let line = manifest
        .lines()
        .find(|line| line.starts_with("systems = "))?;
    if line.contains("\"windows\"") {
        return None;
    }
    let names: Vec<&str> = [("\"linux\"", "Linux"), ("\"darwin\"", "macOS")]
        .into_iter()
        .filter(|(system, _)| line.contains(system))
        .map(|(_, name)| name)
        .collect();
    Some(names.join(" and "))
}

#[cfg(windows)]
pub use windows::{Start, start};

#[cfg(windows)]
mod windows {
    use super::{Backend, backend, default_of, other_systems, variable};
    use crate::{CANT_RUN, NOT_FOUND, search};
    use std::ffi::OsStr;
    use std::io::{self, Read, Write};
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::{env, fs};

    /// What the launcher of a tool in Rust has this program start.
    pub enum Start {
        Executable(PathBuf),
        /// A python.exe and the script for it.
        Python(PathBuf, PathBuf),
    }

    /// `here` is this program, which has the name of the tool, and `path` the PATH to find Python in.
    pub fn start(here: &Path, path: &OsStr) -> Result<Start, (i32, String)> {
        let script = here.with_extension("");
        // Windows doesn't tell capitals apart in the name of a file, so the caller can write this one in any.
        let tool = here.file_stem().and_then(OsStr::to_str).unwrap_or_default();
        let tool = tool.to_ascii_lowercase();
        let text = fs::read(&script).map_err(|error| {
            (
                NOT_FOUND,
                format!("can't read {}, {error}", script.display()),
            )
        })?;
        let default = default_of(&text, &tool).ok_or_else(|| {
            (
                CANT_RUN,
                format!("{} isn't a launcher of {tool}", script.display()),
            )
        })?;
        let variable = variable(&tool);
        let asked = env::var_os(&variable).unwrap_or_default();
        let backend = backend(&asked, default).ok_or_else(|| {
            (
                NOT_FOUND,
                format!(
                    "the backend is '{}', and has to be rust or python",
                    asked.display()
                ),
            )
        })?;

        let bin = here.parent().unwrap_or(here);
        let root = bin.parent().unwrap_or(bin);
        let source = root.join("src");
        let reference = source.join(&tool).join("reference").join(&tool);
        let python = || search::python(path);
        let no_python = || (NOT_FOUND, "python.exe is not on PATH".into());
        if backend != Backend::Python {
            let native = bin.join("native");
            let program = native.join("windows-amd64").join(format!("{tool}.exe"));
            if is_program(&program) {
                // Only a clone can hold an executable that was built from another version of the source.
                if root.join(".git").exists() {
                    check(&python().ok_or_else(no_python)?, &source, &tool)?;
                }
                return Ok(Start::Executable(program));
            }
            let release = native.join("release.json").exists();
            let manifest = fs::read_to_string(source.join(&tool).join("Cargo.toml"));
            let (missing, build, damaged) =
                if let Some(only) = other_systems(&manifest.unwrap_or_default()) {
                    let missing =
                        format!("this tool is only for {only} and has no executable for Windows");
                    (missing, String::new(), false)
                } else if release {
                    // A release has it, so no other version takes its place unless the caller asks.
                    let missing = "the executable for Windows is missing or damaged";
                    (missing.into(), ". Install the plugin again".into(), true)
                } else {
                    let script = source.join("native").join("build.py");
                    let build = format!(
                        ". To build it, which needs Rust, run: python \"{}\" {tool}",
                        script.display()
                    );
                    let missing = "there is no working executable for Windows";
                    (missing.into(), build, false)
                };
            if damaged || backend == Backend::Rust {
                let other = if reference.is_file() {
                    format!(". To run the Python version, set {variable}=python")
                } else {
                    String::new()
                };
                return Err((NOT_FOUND, format!("{missing}{build}{other}")));
            }
            if python().is_none() {
                let why =
                    format!("{missing}, and python.exe is not on PATH to run the Python version");
                return Err((NOT_FOUND, why));
            }
            say_once(&tool, &missing, if release { "" } else { &build });
        }
        if !reference.is_file() {
            return Err((NOT_FOUND, "the Python version is not in this copy".into()));
        }
        Ok(Start::Python(python().ok_or_else(no_python)?, reference))
    }

    /// Whether `path` starts as a program of Windows does. One that can't be read is left to Windows, which says
    /// whether it can run it.
    fn is_program(path: &Path) -> bool {
        if !fs::metadata(path).is_ok_and(|found| found.is_file()) {
            return false;
        }
        let Ok(file) = fs::File::open(path) else {
            return true;
        };
        let mut start = Vec::new();
        file.take(2).read_to_end(&mut start).is_ok() && start == b"MZ"
    }

    /// Has build.py compare the executable of `tool` with the source. It says why when they don't match.
    fn check(python: &Path, source: &Path, tool: &str) -> Result<(), (i32, String)> {
        let status = Command::new(python)
            // It only needs the standard library, and Python starts faster without looking for more.
            .args(["-I", "-S"])
            .arg(source.join("native").join("build.py"))
            .args(["--check", "--target", "windows-amd64", tool])
            .env("NoDefaultCurrentDirectoryInExePath", "1")
            .stdout(io::stderr())
            .status()
            .map_err(|error| {
                (
                    NOT_FOUND,
                    format!("can't run {}, {error}", python.display()),
                )
            })?;
        if status.success() {
            Ok(())
        } else {
            Err((NOT_FOUND, String::new()))
        }
    }

    /// Says that Python runs in place of an executable, unless an earlier call did. A directory of TEMP remembers it,
    /// because creating one writes over nothing. Where it can't be created, every call says it.
    fn say_once(tool: &str, missing: &str, build: &str) {
        let mut once = "";
        // A relative TEMP would lead into the current directory.
        let temp = env::var_os("TEMP").map(PathBuf::from);
        if let Some(temp) = temp.filter(|temp| temp.is_absolute()) {
            let said = temp.join(format!("{tool}-python"));
            match fs::create_dir(&said) {
                Ok(()) => once = ". This is said once",
                Err(_) if said.is_dir() => return,
                Err(_) => {}
            }
        }
        let _ = writeln!(
            io::stderr(),
            "{tool}: {missing}, so the Python version runs{once}{build}"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::{Backend, backend, default_of, other_systems, variable};
    use std::ffi::OsStr;

    fn launcher(last: &str) -> String {
        format!("#!/bin/sh\n# Runs a tool.\n. \"$bin/../src/native/launch.sh\"\n{last}\n")
    }

    #[test]
    fn reads_the_last_line_of_a_launcher() {
        assert_eq!(variable("ue-save"), "UE_SAVE_BACKEND");
        assert_eq!(variable("bpl-xref"), "BPL_XREF_BACKEND");
        for (word, expected) in [
            ("rust", Backend::Rust),
            ("python", Backend::Python),
            ("rust-or-python", Backend::RustOrPython),
        ] {
            let last = format!(r#"launch ue-save {word} "${{UE_SAVE_BACKEND-}}" "$@""#);
            for text in [launcher(&last), launcher(&last).replace('\n', "\r\n"), last] {
                assert_eq!(
                    default_of(text.as_bytes(), "ue-save"),
                    Some(expected),
                    "{text}"
                );
            }
        }
    }

    #[test]
    fn takes_no_other_line() {
        let good = r#"launch ue-save rust "${UE_SAVE_BACKEND-}" "$@""#;
        for last in [
            "",
            r#"launch ue-locres rust "${UE_SAVE_BACKEND-}" "$@""#,
            r#"launch ue-save rust "${UE_LOCRES_BACKEND-}" "$@""#,
            r#"launch ue-save rust "${UE-SAVE_BACKEND-}" "$@""#,
            r#"launch ue-save wine "${UE_SAVE_BACKEND-}" "$@""#,
            r#"launch ue-save "" "${UE_SAVE_BACKEND-}" "$@""#,
            r#"launch ue-save rust "$UE_SAVE_BACKEND" "$@""#,
            r#"launch ue-save rust "${UE_SAVE_BACKEND-}" $@"#,
            r#"launch ue-save rust "${UE_SAVE_BACKEND-}" --x "$@""#,
            r#"launch ue-save rust "${UE_SAVE_BACKEND-}" "$@"; x"#,
            r#"exec launch ue-save rust "${UE_SAVE_BACKEND-}" "$@""#,
            r#"  launch ue-save rust "${UE_SAVE_BACKEND-}" "$@""#,
            &format!("{good}\nexit 0"),
        ] {
            assert_eq!(
                default_of(launcher(last).as_bytes(), "ue-save"),
                None,
                "{last}"
            );
        }
        assert_eq!(default_of(b"", "ue-save"), None);
    }

    #[test]
    fn the_caller_asks_for_rust_or_python() {
        let asked = |text| backend(OsStr::new(text), Backend::RustOrPython);
        assert_eq!(asked(""), Some(Backend::RustOrPython));
        assert_eq!(asked("rust"), Some(Backend::Rust));
        assert_eq!(asked("python"), Some(Backend::Python));
        for text in ["rust-or-python", "Rust", "PYTHON", " rust", "rust ", "x"] {
            assert_eq!(asked(text), None, "{text:?}");
        }
        assert_eq!(
            backend(OsStr::new(""), Backend::Python),
            Some(Backend::Python)
        );
        // A name that is not text is not the empty one.
        #[cfg(unix)]
        let broken: &OsStr = std::os::unix::ffi::OsStrExt::from_bytes(b"\xff");
        #[cfg(windows)]
        let broken: std::ffi::OsString = std::os::windows::ffi::OsStringExt::from_wide(&[0xd800]);
        #[cfg(windows)]
        let broken: &OsStr = &broken;
        assert_eq!(backend(broken, Backend::RustOrPython), None);
    }

    #[test]
    fn names_the_systems_of_a_tool_that_is_not_for_windows() {
        for (manifest, expected) in [
            ("", None),
            ("name = \"x\"", None),
            ("systems = [\"linux\", \"windows\", \"darwin\"]", None),
            ("systems = [\"linux\"]", Some("Linux")),
            ("systems = [\"darwin\"]", Some("macOS")),
            (
                "a\r\nsystems = [\"linux\", \"darwin\"]\r\nb",
                Some("Linux and macOS"),
            ),
        ] {
            assert_eq!(other_systems(manifest).as_deref(), expected, "{manifest}");
        }
    }
}
