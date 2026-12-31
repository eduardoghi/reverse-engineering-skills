//! How a tool that writes files hears an interruption, so that it can end in order. It has
//! dependencies of its own, so a tool that needs it includes this file and not only the folder.
#![forbid(unsafe_code)]

use std::sync::atomic::AtomicBool;
#[cfg(target_os = "linux")]
use std::sync::atomic::Ordering;

/// What the signals that are heard do besides setting the flag, when the caller ignores one of
/// them. While this is true they end the program, as without a handler.
#[cfg(target_os = "linux")]
static ENDS: AtomicBool = AtomicBool::new(true);

/// Whether the caller ignores one of the signals, so the others are able to end the program.
#[cfg(target_os = "linux")]
static CAN_END: AtomicBool = AtomicBool::new(false);

/// Sets `flag` on SIGINT, SIGTERM or SIGHUP, or on what Windows has for them. On Linux, a signal
/// that the caller ignores, as `nohup` does with SIGHUP, stays ignored and the others are still
/// heard. A second interruption changes nothing, because `timeout` sends two at once.
///
/// When the caller ignores one, the others also end the program at once, except while a [`Hold`]
/// keeps them from that. A program that waits for someone to take what it writes can then be ended.
#[cfg(target_os = "linux")]
pub fn listen(flag: &'static AtomicBool) {
    use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
    let signals = [SIGINT, SIGTERM, SIGHUP];
    let ignored = ignored();
    let is_heard = |signal: &i32| ignored & (1 << (signal - 1)) == 0;
    let can_end = !signals.iter().all(is_heard);
    CAN_END.store(can_end, Ordering::SeqCst);
    for signal in signals.into_iter().filter(is_heard) {
        // Without a handler the signal ends the program, and there is nothing else to do.
        let _ = signal_hook::flag::register(signal, flag);
        if can_end {
            // It comes after the one of the flag, which `Hold::release` counts on.
            let _ = signal_hook::flag::register_conditional_default(signal, &ENDS);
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

/// Runs `work`, which writes over a file that a signal would leave cut, and lets the signals end
/// the program again after it. Says whether one came meanwhile, and then the caller has to stop,
/// since that one doesn't come again. It is for a tool that never calls [`listen`].
#[cfg(target_os = "linux")]
#[allow(dead_code)] // Not every tool that includes this file writes over a file.
pub fn defer<T>(flag: &'static AtomicBool, work: impl FnOnce() -> T) -> (T, bool) {
    use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM};
    static IS_OVER: AtomicBool = AtomicBool::new(false);
    let ignored = ignored();
    for signal in [SIGINT, SIGTERM, SIGHUP] {
        if ignored & (1 << (signal - 1)) == 0 {
            // Without a handler the signal ends the program, and there is nothing else to do.
            let _ = signal_hook::flag::register(signal, flag);
            let _ = signal_hook::flag::register_conditional_default(signal, &IS_OVER);
        }
    }
    let done = work();
    // A signal sets the flag before it reads IS_OVER, so it ends the program or is seen here.
    IS_OVER.store(true, Ordering::SeqCst);
    (done, flag.load(Ordering::SeqCst))
}

/// Elsewhere, a later signal ends the program with the status of an interruption.
#[cfg(not(target_os = "linux"))]
#[allow(dead_code)] // Not every tool that includes this file writes over a file.
pub fn defer<T>(flag: &'static AtomicBool, work: impl FnOnce() -> T) -> (T, bool) {
    use std::sync::atomic::Ordering;
    static IS_OVER: AtomicBool = AtomicBool::new(false);
    let _ = ctrlc::try_set_handler(|| {
        flag.store(true, Ordering::SeqCst);
        if IS_OVER.load(Ordering::SeqCst) {
            std::process::exit(130);
        }
    });
    let done = work();
    IS_OVER.store(true, Ordering::SeqCst);
    (done, flag.load(Ordering::SeqCst))
}

/// Keeps the signals from ending the program, while it has a file that this would leave
/// incomplete. It changes something only when the caller of the program ignores one of them, since
/// otherwise they never end it. Dropping it releases them.
pub struct Hold(&'static AtomicBool);

impl Hold {
    /// `flag` is the one that was given to [`listen`].
    pub fn new(flag: &'static AtomicBool) -> Self {
        let hold = Self(flag);
        hold.again();
        hold
    }

    /// Holds the signals again after [`Self::release`].
    pub fn again(&self) {
        #[cfg(target_os = "linux")]
        ENDS.store(false, Ordering::SeqCst);
    }

    /// Lets the signals end the program again. Says whether one came that would have ended it,
    /// and then the caller has to stop, since that one doesn't come again. What the program still
    /// writes then has a few seconds to be taken.
    pub fn release(&self) -> bool {
        #[cfg(target_os = "linux")]
        {
            ENDS.store(true, Ordering::SeqCst);
            // A signal sets the flag before it reads ENDS, so it ends the program or is seen here.
            let came = CAN_END.load(Ordering::SeqCst) && self.0.load(Ordering::SeqCst);
            if came {
                end_later();
            }
            came
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = self.0;
            false
        }
    }
}

impl Drop for Hold {
    fn drop(&mut self) {
        self.release();
    }
}

/// Ends the program with the status of an interruption if it is still here after a while. The
/// signal that would end it while it waits for a reader of its last messages has already come, and
/// no other may follow.
#[cfg(target_os = "linux")]
fn end_later() {
    static STARTED: std::sync::Once = std::sync::Once::new();
    STARTED.call_once(|| {
        let wait = || {
            std::thread::sleep(std::time::Duration::from_secs(5));
            std::process::exit(130);
        };
        // Without a thread, only another signal ends the program.
        let _ = std::thread::Builder::new().spawn(wait);
    });
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    /// Runs itself again after a shell that ignores a signal or none, since a test can't do that
    /// to itself.
    #[test]
    fn a_signal_that_came_while_held_is_told_at_the_release() {
        const CHILD: &str = "RELEASE_AFTER_A_SIGNAL";
        const CAME: i32 = 3;
        static FLAG: AtomicBool = AtomicBool::new(false);
        if std::env::var_os(CHILD).is_some() {
            listen(&FLAG);
            let held = Hold::new(&FLAG);
            let before = held.release();
            held.again();
            signal_hook::low_level::raise(signal_hook::consts::SIGTERM).unwrap();
            let after = held.release();
            std::process::exit(match (before, after, FLAG.load(Ordering::SeqCst)) {
                (false, true, true) => CAME,
                (false, false, true) => 0,
                _ => 1,
            });
        }
        let name = "a_signal_that_came_while_held_is_told_at_the_release";
        // The name of this test without the one of the crate, as the harness takes it.
        let path = module_path!().split_once("::").map_or("", |(_, path)| path);
        // A shell can't undo what was ignored when it started. Not every system has an env that
        // can.
        let env = ["env", "--default-signal=INT,TERM,HUP"];
        let can = std::process::Command::new(env[0])
            .args([env[1], "true"])
            .stderr(std::process::Stdio::null())
            .status();
        let is_clean = can.is_ok_and(|status| status.success());
        let mut words = if is_clean { &env[..] } else { &[] }.to_vec();
        words.extend(["sh", "-c"]);
        for (trap, expected) in [("", 0), ("trap '' HUP;", CAME)] {
            let status = std::process::Command::new(words[0])
                .args(&words[1..])
                .arg(format!("{trap} exec \"$0\" \"$@\""))
                .arg(std::env::current_exe().unwrap())
                .args(["--exact", &format!("{path}::{name}")])
                .env(CHILD, "")
                .stdout(std::process::Stdio::null())
                .status()
                .unwrap();
            assert_eq!(status.code(), Some(expected), "{trap}");
        }
    }
}
