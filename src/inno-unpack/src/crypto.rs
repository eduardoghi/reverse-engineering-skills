//! Checksums, key derivation and XChaCha20, with the choices of Inno Setup.

use std::ffi::OsStr;

use blake2::Blake2bMac512;
use blake2::digest::{KeyInit, Mac};
use chacha20::XChaCha20;
use chacha20::cipher::{KeyIvInit, StreamCipher};

use crate::cursor::array;
use crate::error::{Result, fail};

/// A few seconds of work. The compiler asks for some hundred thousand.
const MAX_ITERATIONS: u32 = 1 << 24;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Checksum {
    Crc32,
    /// What a modified build uses in the place of CRC32.
    Xxh32,
}

impl Checksum {
    pub fn of(self, data: &[u8]) -> u32 {
        match self {
            Checksum::Crc32 => crc32fast::hash(data),
            Checksum::Xxh32 => xxhash_rust::xxh32::xxh32(data, 0),
        }
    }
}

/// SpecialFirstSlice of each TSpecialCryptContextType.
#[derive(Clone, Copy)]
pub enum Special {
    PasswordTest = -1,
    SetupBlock = -2,
    LocationsBlock = -3,
}

pub type Key = [u8; 32];

pub enum Kdf {
    Pbkdf2 {
        salt: [u8; 16],
        iterations: i32,
    },
    /// The modified build, which keys the hash with its salt.
    Blake2b {
        salt: Box<[u8; 64]>,
    },
}

pub struct Scheme {
    pub kdf: Kdf,
    pub nonce: [u8; 24],
    pub test: [u8; 4],
}

impl Scheme {
    /// Turns a password into the key, or fails when the test stored in the installer doesn't match.
    pub fn unlock(&self, password: &OsStr) -> Result<Key> {
        let text = password_utf16(password)?;
        let key = match &self.kdf {
            Kdf::Pbkdf2 { salt, iterations } => {
                let rounds = u32::try_from(*iterations).ok();
                let Some(rounds) = rounds.filter(|rounds| (1..=MAX_ITERATIONS).contains(rounds))
                else {
                    return fail(format!(
                        "{iterations} KDF iterations make no sense, the layout doesn't fit this file"
                    ));
                };
                pbkdf2::pbkdf2_hmac_array::<sha2::Sha256, 32>(&text, salt, rounds)
            }
            Kdf::Blake2b { salt } => {
                let Ok(mut mac) = Blake2bMac512::new_from_slice(salt.as_slice()) else {
                    return fail("the salt can't be used as a key");
                };
                // That build passes the length in characters, so only the first half of the text counts.
                mac.update(text.get(..text.len() / 2).unwrap_or_default());
                array(&mac.finalize().into_bytes(), 16)?
            }
        };
        let mut test = [0; 4];
        self.special(&key, Special::PasswordTest)
            .apply_keystream(&mut test);
        if test == self.test {
            Ok(key)
        } else {
            fail("wrong password")
        }
    }

    pub fn special(&self, key: &Key, context: Special) -> XChaCha20 {
        self.cipher(key, 0, context as i32)
    }

    /// The cipher of a chunk or of a block, with the nonce that InitCryptContext derives from the base one.
    pub fn cipher(&self, key: &Key, start_offset: i64, first_slice: i32) -> XChaCha20 {
        let mut nonce = self.nonce;
        let mask = start_offset.to_le_bytes();
        let mask = mask.into_iter().chain(first_slice.to_le_bytes());
        for (byte, mask) in nonce.iter_mut().zip(mask) {
            *byte ^= mask;
        }
        XChaCha20::new(&(*key).into(), &nonce.into())
    }
}

#[cfg(windows)]
fn password_utf16(password: &OsStr) -> Result<Vec<u8>> {
    use std::os::windows::ffi::OsStrExt;
    Ok(password.encode_wide().flat_map(u16::to_le_bytes).collect())
}

#[cfg(not(windows))]
fn password_utf16(password: &OsStr) -> Result<Vec<u8>> {
    match password.to_str() {
        Some(text) => Ok(text.encode_utf16().flat_map(u16::to_le_bytes).collect()),
        None => fail("the password isn't valid UTF-8"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_iterations_have_a_limit() {
        let message = |iterations| {
            let scheme = Scheme {
                kdf: Kdf::Pbkdf2 {
                    salt: [0; 16],
                    iterations,
                },
                nonce: [0; 24],
                test: [0; 4],
            };
            match scheme.unlock(OsStr::new("a")) {
                Err(crate::error::Error::Installer(message)) => message,
                _ => String::new(),
            }
        };
        assert_eq!(message(1), "wrong password");
        for iterations in [-1, 0, MAX_ITERATIONS.cast_signed() + 1] {
            let start = format!("{iterations} KDF iterations make no sense");
            assert!(message(iterations).starts_with(&start));
        }
    }

    #[test]
    fn the_nonce_mixes_the_offset_and_the_slice() {
        let scheme = Scheme {
            kdf: Kdf::Pbkdf2 {
                salt: [0; 16],
                iterations: 1,
            },
            nonce: [0x5A; 24],
            test: [0; 4],
        };
        let mut nonce = [0x5A; 24];
        let mask = [
            0x55, 0x44, 0x33, 0x22, 0x11, 0, 0, 0, 0xFF, 0xFF, 0xFF, 0xFF,
        ];
        for (byte, mask) in nonce.iter_mut().zip(mask) {
            *byte ^= mask;
        }
        let (mut ours, mut expected) = ([0; 40], [0; 40]);
        scheme
            .cipher(&[7; 32], 0x11_2233_4455, -1)
            .apply_keystream(&mut ours);
        XChaCha20::new(&[7; 32].into(), &nonce.into()).apply_keystream(&mut expected);
        assert_eq!(ours, expected);
    }
}
