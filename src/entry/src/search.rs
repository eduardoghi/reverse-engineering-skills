//! Finds the program that runs a script, without running anything and without the current
//! directory, which can be the one under analysis.

use crate::line::Runtime;
use crate::shim;
use std::ffi::OsStr;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::{env, fs};

/// The Python of PATH. A python.bat isn't a program, and the one of pyenv-win stands for a python.exe,
/// which is found here.
pub fn python(path: &OsStr) -> Option<PathBuf> {
    directories(path).find_map(|directory| {
        let program = directory.join("python.exe");
        if is_file(&program) {
            Some(program)
        } else {
            pyenv(&directory)
        }
    })
}

/// The bash of PATH that is of Git for Windows, MSYS2 or Cygwin, and its runtime. A shim of Scoop stands
/// for the one that its bash.shim names. Another one, such as the ones that WSL puts in System32 and in
/// WindowsApps, has other paths.
pub fn bash(path: &OsStr) -> Option<(PathBuf, Runtime)> {
    directories(path).find_map(|directory| {
        let program = directory.join("bash.exe");
        if !is_file(&program) {
            return None;
        }
        with_runtime(program).or_else(|| shimmed(&directory).and_then(with_runtime))
    })
}

fn with_runtime(program: PathBuf) -> Option<(PathBuf, Runtime)> {
    let runtime = runtime(program.parent()?)?;
    is_file(&program).then_some((program, runtime))
}

/// The program that the bash.shim of `directory` names. The shim isn't run to learn it.
fn shimmed(directory: &Path) -> Option<PathBuf> {
    let mut text = String::new();
    let file = fs::File::open(directory.join("bash.shim")).ok()?;
    file.take(shim::LIMIT as u64 + 1)
        .read_to_string(&mut text)
        .ok()?;
    shim::bash(&text).map(PathBuf::from)
}

/// The entries of PATH that don't depend on the current directory or drive.
fn directories(path: &OsStr) -> impl Iterator<Item = PathBuf> {
    env::split_paths(path).filter(|directory| directory.is_absolute())
}

/// The runtime of MSYS2 or Cygwin where the bash of `directory` loads it from. The bash in the bin of Git
/// only starts the one of usr\bin.
fn runtime(directory: &Path) -> Option<Runtime> {
    let beside = |name| is_file(&directory.join(name));
    let in_usr = || {
        directory
            .parent()
            .is_some_and(|root| is_file(&root.join("usr").join("bin").join("msys-2.0.dll")))
    };
    if beside("msys-2.0.dll") {
        Some(Runtime::Msys)
    } else if beside("cygwin1.dll") {
        Some(Runtime::Cygwin)
    } else {
        in_usr().then_some(Runtime::Msys)
    }
}

/// The links that the Store puts in WindowsApps can't be opened, so this doesn't follow them.
fn is_file(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok_and(|found| !found.is_dir())
}

/// The python.exe of a pyenv-win whose shims are in `directory`, for the version of PYENV_VERSION or
/// the global one. The one of a .python-version isn't read, because it can be a file under analysis.
fn pyenv(directory: &Path) -> Option<PathBuf> {
    let root = directory.parent()?;
    if !is_file(&directory.join("python.bat")) || !is_file(&root.join("libexec").join("pyenv.vbs"))
    {
        return None;
    }
    let chosen = env::var("PYENV_VERSION")
        .ok()
        .filter(|chosen| !chosen.trim().is_empty());
    let chosen = chosen.or_else(|| fs::read_to_string(root.join("version")).ok())?;
    chosen
        .split_whitespace()
        .filter(|version| is_name(version))
        .map(|version| root.join("versions").join(version).join("python.exe"))
        .find(|program| is_file(program))
}

/// Whether it is the name of one directory, and not a path that leads elsewhere.
fn is_name(text: &str) -> bool {
    let mut parts = Path::new(text).components();
    matches!(
        (parts.next(), parts.next()),
        (Some(Component::Normal(_)), None)
    ) && !text.contains(':')
}
