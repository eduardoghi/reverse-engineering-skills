//! How a tool that writes files hears an interruption, so that it can end in order. It has
//! dependencies of its own, so a tool that needs it includes this file and not only the folder.
#![forbid(unsafe_code)]

use std::sync::atomic::AtomicBool;

/// Sets `flag` on SIGINT, SIGTERM or SIGHUP, or on what Windows has for them. On Linux, a signal
/// that the caller ignores, as `nohup` does with SIGHUP, stays ignored and the others are still
/// heard. A second interruption changes nothing, because `timeout` sends two at once.
#[cfg(target_os = "linux")]
pub fn listen(flag: &'static AtomicBool) {
    use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
    let ignored = ignored();
    for signal in [SIGINT, SIGTERM, SIGHUP] {
        if ignored & (1 << (signal - 1)) == 0 {
            // Without a handler the signal ends the program, and there is nothing else to do.
            let _ = signal_hook::flag::register(signal, flag);
        }
    }
}

/// The ignored signals, one bit each from signal 1. Without /proc, none is taken as ignored.
#[cfg(target_os = "linux")]
fn ignored() -> u128 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let mask = status.lines().find_map(|line| line.strip_prefix("SigIgn:"));
    mask.and_then(|mask| u128::from_str_radix(mask.trim(), 16).ok())
        .unwrap_or(0)
}

/// Elsewhere, an ignored signal among them leaves all of them without a handler.
#[cfg(not(target_os = "linux"))]
pub fn listen(flag: &'static AtomicBool) {
    let _ = ctrlc::try_set_handler(|| flag.store(true, std::sync::atomic::Ordering::Relaxed));
}
