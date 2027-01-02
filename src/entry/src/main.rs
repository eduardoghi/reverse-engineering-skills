//! Starts a tool of bin/ on Windows. It is copied there with the name of each tool, runs the script
//! of that name with the interpreter that its first line asks for, and gives it the arguments as they
//! were written. Python gets the command line of the caller, and bash, which reads one by rules of its
//! own, gets each argument of it in quotes. The script of a tool written in Rust is a shell launcher, for
//! which native.rs says what to start.

#[cfg(any(windows, test))]
mod line;
#[cfg(any(windows, test))]
mod native;
#[cfg(windows)]
mod search;
#[cfg(any(windows, test))]
mod shim;
#[cfg(windows)]
mod windows;

/// When the tool can't run, as a shell says it.
#[cfg(windows)]
const NOT_FOUND: i32 = 127;
const CANT_RUN: i32 = 126;

#[cfg(windows)]
fn run() -> Result<i32, (i32, String)> {
    use std::ffi::OsString;
    use std::io::{BufRead, BufReader, Read};
    use std::os::windows::process::CommandExt;
    use std::{env, fs, process::Command};

    let here = env::current_exe()
        .map_err(|error| (NOT_FOUND, format!("its own path is unknown, {error}")))?;
    let script = here.with_extension("");
    let missing = |error| {
        (
            NOT_FOUND,
            format!("can't read {}, {error}", script.display()),
        )
    };
    let mut first = Vec::new();
    let file = fs::File::open(&script).map_err(missing)?;
    BufReader::new(file.take(256))
        .read_until(b'\n', &mut first)
        .map_err(missing)?;

    let path = env::var_os("PATH").unwrap_or_default();
    let missing = |name| (NOT_FOUND, format!("{name} is not on PATH"));
    // The program to start, the script that it gets when it is an interpreter, and the runtime of a bash.
    let (program, script, bash) = match first.trim_ascii_end() {
        b"#!/usr/bin/env python3" => {
            let program = search::python(&path).ok_or_else(|| missing("python.exe"))?;
            (program, Some(script), None)
        }
        b"#!/usr/bin/env bash" => {
            let name = "a bash.exe of Git for Windows, MSYS2 or Cygwin";
            let (program, runtime) = search::bash(&path).ok_or_else(|| missing(name))?;
            (program, Some(script), Some(runtime))
        }
        b"#!/bin/sh" => match native::start(&here, &path)? {
            native::Start::Executable(program) => (program, None, None),
            native::Start::Python(program, script) => (program, Some(script), None),
        },
        _ => {
            return Err((
                CANT_RUN,
                format!("{} names no known interpreter", script.display()),
            ));
        }
    };

    let line = windows::command_line();
    let mut command = Command::new(&program);
    // So that a program that the tool runs by name doesn't come from the current directory either.
    command.env("NoDefaultCurrentDirectoryInExePath", "1");
    if let Some(script) = script {
        // In quotes even without a blank in it, because the bash of Git takes an apostrophe or a brace of a
        // bare argument for itself, and the directory of the plugin can have one.
        let mut quoted = OsString::from("\"");
        quoted.push(script);
        quoted.push("\"");
        command.raw_arg(quoted);
    }
    let rest = line::arguments(&line);
    if let Some(runtime) = bash {
        // The option that has the runtime leave wildcards and @file alone, after what the caller has in it.
        let variable = match runtime {
            line::Runtime::Msys => "MSYS",
            line::Runtime::Cygwin => "CYGWIN",
        };
        let mut options = env::var_os(variable).unwrap_or_default();
        options.push(" noglob");
        command.env(variable, options);
        for argument in line::split(rest) {
            let word = line::for_bash(&argument, runtime).ok_or_else(|| {
                let text = windows::text(&argument);
                (
                    CANT_RUN,
                    format!("this bash can't be given the argument {}", text.display()),
                )
            })?;
            command.raw_arg(windows::text(&word));
        }
    } else if !rest.is_empty() {
        command.raw_arg(windows::text(rest));
    }
    windows::leave_interruptions();
    let mut child = command.spawn().map_err(|error| {
        (
            CANT_RUN,
            format!("can't run {}, {error}", program.display()),
        )
    })?;
    let job = windows::tie(&child);
    let status = child
        .wait()
        .map_err(|error| (CANT_RUN, format!("lost {}, {error}", program.display())))?;
    job.release();
    Ok(status.code().unwrap_or(CANT_RUN))
}

#[cfg(not(windows))]
fn run() -> Result<i32, (i32, String)> {
    Err((CANT_RUN, "it only serves Windows".into()))
}

fn main() {
    let status = run().unwrap_or_else(|(status, why)| {
        use std::io::Write;
        let name = std::env::current_exe().ok();
        let name = name
            .as_deref()
            .and_then(|path| path.file_stem())
            .unwrap_or_default();
        // Empty when what ran has already said why.
        if !why.is_empty() {
            let _ = writeln!(std::io::stderr(), "{}: {why}", name.display());
        }
        status
    });
    std::process::exit(status);
}
