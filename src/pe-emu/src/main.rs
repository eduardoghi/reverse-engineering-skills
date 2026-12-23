#![forbid(unsafe_code)]

use std::process::ExitCode;

fn main() -> ExitCode {
    pe_emu::cli::main(std::env::args_os())
}
