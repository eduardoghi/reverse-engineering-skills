//! A warning that stderr refuses.
#![allow(clippy::unwrap_used)]
#![cfg(any(target_os = "linux", windows))]

use std::fs::{self, File};
use std::path::PathBuf;
use std::process::Command;

const FILE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../tests/fixtures/ue/locres/ue4.27/SomeDLC/en/SomeDLC.locres"
);

/// A stderr that refuses what is written, `/dev/full` or on Windows a file only open for reading.
fn refusing() -> File {
    if cfg!(windows) {
        File::open(FILE).unwrap()
    } else {
        File::options().write(true).open("/dev/full").unwrap()
    }
}

/// The warning can be the only sign that something is off, so 0 doesn't stay when stderr refuses it.
#[test]
fn a_warning_that_stderr_refuses_is_a_failure() {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("trailing.locres");
    fs::write(&path, [fs::read(FILE).unwrap(), b"end".to_vec()].concat()).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_ue-locres"));
    command.arg(&path);
    let warned = command.output().unwrap();
    assert_eq!(warned.status.code(), Some(0));
    assert!(warned.stderr.starts_with(b"ue-locres: "));
    let lost = command.stderr(refusing()).output().unwrap();
    assert_eq!((lost.status.code(), lost.stdout), (Some(1), warned.stdout));
    // A stream that the caller closed isn't one that refuses.
    #[cfg(unix)]
    {
        let mut shell = Command::new("sh");
        shell.args([
            "-c",
            "exec \"$0\" \"$@\" 2>&-",
            env!("CARGO_BIN_EXE_ue-locres"),
        ]);
        assert_eq!(shell.arg(&path).output().unwrap().status.code(), Some(0));
    }
}
