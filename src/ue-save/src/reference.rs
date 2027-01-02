//! A call with --oodle runs the Python version in reference/. Reading Oodle blocks takes the
//! library that the user names, and this executable loads none.
//!
//! The command line goes to Python as it came, so what it prints and the status are the ones of
//! that version, also for what is wrong in it.

use std::env;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::TOOL;
use crate::common::complain;

/// The status of the launchers when nothing ran, because 1 and 2 say what was found in a file.
const NOT_RUN: u8 = 127;

/// Whether an argument is --oodle as argparse takes it, in full or shortened, alone or with =LIB.
/// It counts wherever it stands, so that Python also decides about what is wrong around it.
pub fn asks_for_oodle(arg: &OsStr) -> bool {
    let mut parts = arg.as_encoded_bytes().split(|&byte| byte == b'=');
    let name = parts.next().unwrap_or_default();
    // No other option starts with --o.
    name.len() >= "--o".len() && b"--oodle".starts_with(name)
}

/// Runs the Python version with these arguments.
pub fn run(args: impl Iterator<Item = OsString>) -> ExitCode {
    match script().filter(|script| script.is_file()) {
        Some(script) => python(&script, args),
        None => refuse("the Python version is not in this copy, and --oodle needs it"),
    }
}

fn refuse(why: &str) -> ExitCode {
    complain(TOOL, why);
    ExitCode::from(NOT_RUN)
}

/// The Python version of the copy that has this executable in bin/native/SYSTEM.
fn script() -> Option<PathBuf> {
    let executable = env::current_exe().ok()?;
    let native = executable.parent()?.parent()?;
    let bin = native.parent()?;
    let is = |folder: &Path, name| folder.file_name() == Some(OsStr::new(name));
    // An executable that was copied elsewhere must not run what happens to be near it.
    if !is(native, "native") || !is(bin, "bin") {
        return None;
    }
    let source = bin.parent()?.join("src");
    Some(source.join(TOOL).join("reference").join(TOOL))
}

/// Python takes the place of this process, so signals and the status are its own.
#[cfg(unix)]
fn python(script: &Path, args: impl Iterator<Item = OsString>) -> ExitCode {
    use std::io::ErrorKind;
    use std::os::unix::process::CommandExt;

    let error = Command::new("python3").arg(script).args(args).exec();
    if error.kind() == ErrorKind::NotFound {
        refuse("--oodle needs the Python version, and python3 is not on PATH")
    } else {
        refuse(&format!("can't run python3 for --oodle: {error}"))
    }
}

#[cfg(windows)]
fn python(script: &Path, args: impl Iterator<Item = OsString>) -> ExitCode {
    let Some(python) = find_python() else {
        return refuse("--oodle needs the Python version, and python.exe is not on PATH");
    };
    // Ctrl+C goes to every process of the console. This one stays to pass on the status of Python.
    let _ = ctrlc::set_handler(|| {});
    match Command::new(python).arg(script).args(args).status() {
        // ExitCode only takes a byte, and a status of Windows can be larger.
        Ok(status) => std::process::exit(status.code().unwrap_or(1)),
        Err(error) => refuse(&format!("can't run python.exe for --oodle: {error}")),
    }
}

/// The python.exe that src/native/launch.cmd would run. It never comes from the current folder,
/// which can be the one under analysis, so a relative entry of PATH is taken from the folder of
/// Windows.
#[cfg(windows)]
fn find_python() -> Option<PathBuf> {
    let windows = PathBuf::from(env::var_os("SystemRoot")?);
    // The aliases of the Microsoft Store are links that can't be followed, and they run.
    let exists = |file: &Path| std::fs::symlink_metadata(file).is_ok_and(|found| !found.is_dir());
    for entry in env::split_paths(&env::var_os("PATH")?) {
        let folder = windows.join(&entry);
        if entry.as_os_str().is_empty() || !folder.is_absolute() {
            continue;
        }
        let python = folder.join("python.exe");
        if exists(&python) {
            return Some(python);
        }
        // pyenv-win has a python.bat instead, which calls programs by name and takes the version
        // from the current folder, so it must not run. pyenv.vbs says the version, which from the
        // folder of Windows is the global one or PYENV_VERSION.
        let pyenv = folder.join(r"..\libexec\pyenv.vbs");
        if !exists(&folder.join("python.bat")) || !exists(&pyenv) {
            continue;
        }
        let Ok(said) = Command::new(windows.join(r"System32\cscript.exe"))
            .arg("//nologo")
            .arg(&pyenv)
            .arg("vname")
            .current_dir(&windows)
            .stderr(std::process::Stdio::inherit())
            .output()
        else {
            continue;
        };
        let versions = folder.join(r"..\versions");
        let found = String::from_utf8_lossy(&said.stdout)
            .lines()
            .filter(|version| !version.is_empty())
            .map(|version| versions.join(version).join("python.exe"))
            .find(|python| exists(python));
        if found.is_some() {
            return found;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn takes_oodle_as_argparse_does() {
        for given in [
            "--oodle", "--oodl", "--ood", "--oo", "--o", "--oodle=", "--o=a=b", "--oo=x y",
        ] {
            assert!(asks_for_oodle(OsStr::new(given)), "{given}");
        }
        for given in [
            "--",
            "-o",
            "-oodle",
            "--oodles",
            "--oodle-x",
            "--O",
            "oodle",
            "--o x",
            " --oodle",
            "",
            "--depth",
        ] {
            assert!(!asks_for_oodle(OsStr::new(given)), "{given}");
        }
    }
}
