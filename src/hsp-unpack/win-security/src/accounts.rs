//! Local accounts that the tests act as, to see what a file lets another person do. This needs an
//! administrator and changes the machine, so the tests only do it where they are told to.

use std::hash::{BuildHasher, RandomState};
use std::io::{self, Write};
use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
use std::ptr;

use windows_sys::Win32::NetworkManagement::NetManagement::{
    NetUserAdd, NetUserDel, UF_DONT_EXPIRE_PASSWD, UF_SCRIPT, USER_INFO_1, USER_PRIV_USER,
};
use windows_sys::Win32::Security::{
    ImpersonateLoggedOnUser, LOGON32_LOGON_NETWORK, LOGON32_PROVIDER_DEFAULT, LogonUserW,
    RevertToSelf,
};

/// Whether the tests may change the machine, as with accounts and virtual disks, which a variable says.
/// In CI it has to be there, so that they are never left out without anyone seeing it.
pub fn are_allowed() -> bool {
    let is_set = |name| std::env::var_os(name).is_some_and(|value| !value.is_empty());
    let is_allowed = is_set("HSP_UNPACK_ACCOUNT_TESTS");
    assert!(
        is_allowed || !is_set("CI"),
        "HSP_UNPACK_ACCOUNT_TESTS has to be set in CI, where these tests can't be left out"
    );
    is_allowed
}

/// An account of this machine without any privilege, which is removed when this is dropped.
pub struct Account {
    name: String,
    token: OwnedHandle,
    // After the token, so that nothing is logged on when the account goes away.
    _user: User,
}

/// The name of an account that was made.
struct User(Vec<u16>);

impl Account {
    /// Makes an account with a random password, which nothing but this function sees.
    pub fn create(name: &str) -> io::Result<Self> {
        let mut user = wide(name);
        // A new state has random keys. The start has a letter of each kind, a digit and a sign, as
        // the rules for passwords ask. They also refuse one with a part of the name, such as the
        // number in `hspt-c64-killed`, when it has three characters or more, so no three are together.
        let random = [(); 3].map(|()| RandomState::new().hash_one(0).to_ne_bytes());
        let pairs = random
            .as_flattened()
            .iter()
            .map(|byte| format!("-{byte:02x}"));
        let mut password = wide(&format!("A!a1{}", pairs.collect::<String>()));
        let account = USER_INFO_1 {
            usri1_name: user.as_mut_ptr(),
            usri1_password: password.as_mut_ptr(),
            usri1_password_age: 0,
            usri1_priv: USER_PRIV_USER,
            usri1_home_dir: ptr::null_mut(),
            usri1_comment: ptr::null_mut(),
            usri1_flags: UF_SCRIPT | UF_DONT_EXPIRE_PASSWD,
            usri1_script_path: ptr::null_mut(),
        };
        // SAFETY: level 1 takes a USER_INFO_1, whose texts end in a zero and stay until the end of
        // the function, and where null stands for no text. The last pointer may be null.
        let code =
            unsafe { NetUserAdd(ptr::null(), 1, (&raw const account).cast(), ptr::null_mut()) };
        if code != 0 {
            return Err(io::Error::from_raw_os_error(code as i32));
        }
        let user = User(user);
        let mut token = ptr::null_mut();
        let this_machine = wide(".");
        // SAFETY: the three texts end in a zero, and `token` can be written.
        let done = unsafe {
            LogonUserW(
                user.0.as_ptr(),
                this_machine.as_ptr(),
                password.as_ptr(),
                LOGON32_LOGON_NETWORK,
                LOGON32_PROVIDER_DEFAULT,
                &mut token,
            )
        };
        if done == 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(Self {
            name: name.to_owned(),
            // SAFETY: the call gave this handle, which is open, and nothing else has it to close it.
            token: unsafe { OwnedHandle::from_raw_handle(token) },
            _user: user,
        })
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// Does something as this account, on this thread alone.
    pub fn run<T>(&self, work: impl FnOnce() -> T) -> io::Result<T> {
        // SAFETY: the token is open while `self` is.
        if unsafe { ImpersonateLoggedOnUser(self.token.as_raw_handle()) } == 0 {
            return Err(io::Error::last_os_error());
        }
        let _own = Own;
        Ok(work())
    }
}

/// Gives the thread its own account back, also when a test fails in the middle.
struct Own;

impl Drop for Own {
    fn drop(&mut self) {
        // SAFETY: the call takes nothing.
        if unsafe { RevertToSelf() } == 0 {
            // Nothing may go on as somebody else.
            std::process::abort();
        }
    }
}

impl Drop for User {
    fn drop(&mut self) {
        // SAFETY: the name ends in a zero.
        let code = unsafe { NetUserDel(ptr::null(), self.0.as_ptr()) };
        if code != 0 {
            let error = io::Error::from_raw_os_error(code as i32);
            // What a test prints is only shown when it fails, and this has to be seen.
            let name = String::from_utf16_lossy(&self.0);
            let name = name.trim_end_matches('\0');
            let _ = writeln!(io::stderr(), "LEFT BEHIND, the account {name}: {error}");
        }
    }
}

fn wide(text: &str) -> Vec<u16> {
    text.encode_utf16().chain([0]).collect()
}
