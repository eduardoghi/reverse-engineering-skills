//! Writes the saves that the tests read.
#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

use miniz_oxide::deflate::compress_to_vec_zlib;

/// A folder that goes away with the test.
pub struct Folder(PathBuf);

impl Folder {
    pub fn new() -> Self {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let (process, next) = (std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        let path = std::env::temp_dir().join(format!("ue-save-{process}-{next}"));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    pub fn write(&self, name: &str, data: &[u8]) -> PathBuf {
        let path = self.path(name);
        fs::write(&path, data).unwrap();
        path
    }

    /// The names of what is in it, in order.
    pub fn names(&self) -> Vec<String> {
        let entries = fs::read_dir(&self.0).unwrap();
        let mut names: Vec<_> = entries
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        names
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn command() -> Command {
    Command::new(env!("CARGO_BIN_EXE_ue-save"))
}

/// The exit code, stdout and stderr.
pub fn run(command: &mut Command) -> (i32, String, String) {
    let Output {
        status,
        stdout,
        stderr,
    } = command.output().unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (status.code().unwrap(), text(stdout), text(stderr))
}

pub fn props(path: &Path, depth: &str) -> (i32, String, String) {
    run(command().arg("props").arg(path).args(["--depth", depth]))
}

pub fn fstring(text: &str) -> Vec<u8> {
    let mut out = (text.len() as i32 + 1).to_le_bytes().to_vec();
    out.extend(text.as_bytes());
    out.push(0);
    out
}

/// A save of UE 4.27, or of the UE5 package version when there is one, with these properties.
pub fn save(ue5: Option<i32>, properties: &[Vec<u8>]) -> Vec<u8> {
    let mut out = b"GVAS".to_vec();
    out.extend(if ue5.is_some() { 3i32 } else { 2 }.to_le_bytes());
    out.extend(522i32.to_le_bytes());
    out.extend(ue5.map(i32::to_le_bytes).into_iter().flatten());
    for number in [if ue5.is_some() { 5u16 } else { 4 }, 27, 0] {
        out.extend(number.to_le_bytes());
    }
    out.extend(0u32.to_le_bytes());
    out.extend(fstring("branch"));
    out.extend(3i32.to_le_bytes());
    out.extend(0i32.to_le_bytes());
    out.extend(fstring("/Script/Game.Save"));
    out.extend(properties.concat());
    out.extend(fstring("None"));
    // The flag for no object GUID.
    out.extend([0; 4]);
    out
}

/// A property with the tag of UE 4.27. `types` is what the tag has for its kind.
pub fn property(name: &str, kind: &str, types: &[u8], value: &[u8]) -> Vec<u8> {
    let mut out = fstring(name);
    out.extend(fstring(kind));
    out.extend((value.len() as i32).to_le_bytes());
    out.extend(0i32.to_le_bytes());
    out.extend(types);
    out.push(0);
    out.extend(value);
    out
}

pub fn int(name: &str, value: i32) -> Vec<u8> {
    property(name, "IntProperty", &[], &value.to_le_bytes())
}

pub fn chunk(blocks: &[(Vec<u8>, u64)], block_size: u64) -> Vec<u8> {
    let packed: u64 = blocks.iter().map(|(block, _)| block.len() as u64).sum();
    let size: u64 = blocks.iter().map(|(_, size)| size).sum();
    let mut out = Vec::new();
    for number in [0x9E2A_83C1, block_size, packed, size] {
        out.extend(number.to_le_bytes());
    }
    for (block, size) in blocks {
        out.extend((block.len() as u64).to_le_bytes());
        out.extend(size.to_le_bytes());
    }
    for (block, _) in blocks {
        out.extend(block);
    }
    out
}

/// One chunk for each `block_size` bytes, as Unreal writes them.
pub fn chunks(data: &[u8], block_size: usize) -> Vec<u8> {
    let one = |block: &[u8]| {
        let packed = compress_to_vec_zlib(block, 1);
        chunk(&[(packed, block.len() as u64)], block_size as u64)
    };
    data.chunks(block_size).flat_map(one).collect()
}
