//! Where each file goes, given a name that comes from the installer.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::common::{escape_os, is_device};
use crate::error::shorten;
use crate::output::fold;

/// How the name of the folder for files that aren't complete starts.
pub const STAGING: &str = ".inno-unpack-";

const SEPARATORS: [char; 2] = ['\\', '/'];
const BRACES: [char; 2] = ['{', '}'];

/// A part of a destination as a name that every system takes, or nothing when none of it is left.
fn safe_name(part: &str) -> String {
    let kept = part.chars().filter(|char| !BRACES.contains(char));
    let part: String = kept
        .map(|char| match char {
            '<' | '>' | ':' | '"' | '|' | '?' | '*' | '\0'..='\x1f' => '_',
            // Windows gives a long name a short one, such as PROGRA~1, and would take it for that other file.
            '~' if cfg!(windows) => '_',
            _ => char,
        })
        .collect();
    // Windows ignores trailing dots and spaces. Removing them also turns ".." into nothing.
    let part = part.trim_end_matches([' ', '.']);
    // The second is the folder of extract.
    if is_device(part) || part.to_lowercase().starts_with(STAGING) {
        format!("_{part}")
    } else {
        part.to_owned()
    }
}

/// Maps a destination such as {app}\sub\file.exe to a path that stays under the output.
pub fn safe_relative(destination: &str) -> PathBuf {
    let names = destination.split(SEPARATORS).map(safe_name);
    let mut path: PathBuf = names.filter(|name| !name.is_empty()).collect();
    if path.as_os_str().is_empty() {
        path.push("unnamed");
    }
    path
}

/// The destination with x for each constant such as {app}, whose value only Setup knows. One constant can hold others, as in
/// {reg:HKLM\Software\X,Path|{pf}\X}, one that isn't closed goes to the end, and {{ is a brace.
fn without_constants(destination: &str) -> String {
    let mut plain = String::new();
    let mut depth = 0;
    let mut chars = destination.chars().peekable();
    while let Some(char) = chars.next() {
        let is_brace = char == '{' && chars.next_if_eq(&'{').is_some();
        match char {
            '{' if !is_brace => {
                if depth == 0 {
                    plain.push('x');
                }
                depth += 1;
            }
            '}' if depth > 0 => depth -= 1,
            _ if depth == 0 => plain.push(char),
            _ => {}
        }
    }
    plain
}

/// Whether safe_relative changes more than the constants, such as {app}, which every installer has.
pub fn loses_name(destination: &str) -> bool {
    let plain = without_constants(destination);
    let parts = || plain.split(SEPARATORS);
    parts().all(str::is_empty) || parts().any(|part| safe_name(part) != part)
}

/// The same path for two names that the file system takes as one.
pub fn normalized(path: &Arc<Path>) -> Arc<Path> {
    if cfg!(windows) {
        Path::new(&fold(&path.to_string_lossy())).into()
    } else {
        path.clone()
    }
}

/// Names already given, so that variants that share a destination, such as one per language, get numbered names. All of
/// them together can be as long as the metadata, so they are shared and not copied.
#[derive(Default)]
pub struct Names {
    taken: HashMap<Arc<Path>, Vec<u8>>,
    given: HashMap<(Arc<Path>, Vec<u8>), Arc<Path>>,
    /// The next number to try for a path. The ones before it are all taken.
    next: HashMap<Arc<Path>, u32>,
}

impl Names {
    /// A name for a file with this content, the same one when both were seen before.
    pub fn unique(&mut self, path: Arc<Path>, digest: &[u8]) -> Arc<Path> {
        let base = normalized(&path);
        if let Some(name) = self.given.get(&(base.clone(), digest.to_vec())) {
            return name.clone();
        }
        let mut number = self.next.get(&base).copied().unwrap_or(1);
        // The short names of Windows have the ~ before the extension.
        let mark = if cfg!(windows) && path.extension().is_none() {
            '_'
        } else {
            '~'
        };
        loop {
            let name = if number > 1 {
                let mut name = path.as_os_str().to_owned();
                name.push(format!("{mark}{number}"));
                PathBuf::from(name).into()
            } else {
                path.clone()
            };
            let owner = self.taken.entry(normalized(&name));
            let owner = owner.or_insert_with(|| digest.to_vec()).clone();
            number += 1;
            self.next.insert(base.clone(), number);
            let found = owner == digest;
            let given = self.given.entry((base.clone(), owner));
            given.or_insert_with(|| name.clone());
            if found {
                return name;
            }
        }
    }
}

/// The output directory with its links resolved.
pub struct Root {
    pub path: PathBuf,
    /// What must not be replaced, with its links resolved as well.
    installer: PathBuf,
    /// What exists and was found to be inside.
    inside: HashSet<PathBuf>,
}

impl Root {
    pub fn create(path: &Path, installer: &Path) -> io::Result<Self> {
        fs::create_dir_all(path)?;
        Ok(Root {
            path: path.canonicalize()?,
            installer: installer.canonicalize()?,
            inside: HashSet::new(),
        })
    }

    /// Why nothing can be written to this path, given what already exists. A link that can't be followed may lead anywhere.
    pub fn refusal(&mut self, relative: &Path) -> Option<&'static str> {
        const LEAVES: &str = "leaves the output directory";
        let mut path = self.path.clone();
        for part in relative.components() {
            path.push(part);
            if self.inside.contains(&path) {
                continue;
            }
            match path.canonicalize() {
                Ok(real) if real == self.installer => return Some("is the installer itself"),
                Ok(real) if !real.starts_with(&self.path) => return Some(LEAVES),
                Ok(_) => self.inside.insert(path.clone()),
                Err(_) => return path.is_symlink().then_some(LEAVES),
            };
        }
        None
    }
}

/// A path for a message, without the prefix that a resolved one has on Windows.
pub fn shown(path: &Path) -> String {
    let text = shorten(escape_os(path.as_os_str()));
    match text.strip_prefix(r"\\?\").filter(|_| cfg!(windows)) {
        Some(rest) => match rest.strip_prefix(r"UNC\") {
            Some(share) => format!(r"\\{share}"),
            None => rest.to_owned(),
        },
        None => text,
    }
}

/// Matches a name, as UTF-32, against a shell pattern the way fnmatch does in Python, where `*` also crosses separators.
/// The name is read again from the last star and never kept, because the one of a file that isn't in the installer can be as
/// long as the metadata.
pub fn glob(pattern: &[char], mut name: impl Iterator<Item = u32> + Clone) -> bool {
    let mut p = 0;
    let mut star = None;
    loop {
        let mut after = name.clone();
        let Some(char) = after.next() else {
            break;
        };
        let rest = pattern.get(p..).unwrap_or_default();
        if rest.first() == Some(&'*') {
            p += 1;
            star = Some((p, after));
        } else if let Some(size) = match_one(rest, char) {
            p += size;
            name = after;
        } else if let Some((start, next)) = &mut star {
            // Give the last star one more character.
            p = *start;
            name = next.clone();
            next.next();
        } else {
            return false;
        }
    }
    let mut rest = pattern.iter().skip(p);
    rest.all(|char| *char == '*')
}

/// Size of the pattern item that matches the character, if the first one does.
fn match_one(pattern: &[char], char: u32) -> Option<usize> {
    let (&first, rest) = pattern.split_first()?;
    if first == '[' {
        let negated = rest.first() == Some(&'!');
        let rest = rest.get(usize::from(negated)..).unwrap_or_default();
        // A bracket right after the opening one is part of the set, and one never closed is just a bracket.
        if let Some(end) = rest.iter().skip(1).position(|char| *char == ']') {
            let mut set = rest.get(..=end).unwrap_or_default();
            let mut inside = false;
            while let Some((&first, after)) = set.split_first() {
                if let ['-', last, after @ ..] = after {
                    inside |= (first.into()..=u32::from(*last)).contains(&char);
                    set = after;
                } else {
                    inside |= u32::from(first) == char;
                    set = after;
                }
            }
            return (inside != negated).then_some(3 + usize::from(negated) + end);
        }
    }
    (first == '?' || u32::from(first) == char).then_some(1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn destinations_stay_inside_the_output() {
        let cases = [
            ("{app}\\sub\\file.exe", "app/sub/file.exe"),
            ("..\\..\\C:\\a", "C_/a"),
            ("\\\\server\\share", "server/share"),
            ("{app}\\. . .\\nul.txt", "app/_nul.txt"),
            ("com\u{b9}", "_com\u{b9}"),
            ("CON", "_CON"),
            ("CONIN$", "_CONIN$"),
            ("CONOUT$.log", "_CONOUT$.log"),
            ("COM0", "_COM0"),
            ("NUL .txt", "_NUL .txt"),
            ("CONSOLE.txt", "CONSOLE.txt"),
            ("com10", "com10"),
            ("...", "unnamed"),
            ("a\u{1}b/c", "a_b/c"),
            (".Inno-Unpack-1-0\\a", "_.Inno-Unpack-1-0/a"),
        ];
        for (name, expected) in cases {
            assert_eq!(safe_relative(name), Path::new(expected), "{name}");
        }
    }

    #[test]
    fn a_constant_is_not_a_lost_name() {
        for (name, expected) in [
            ("{app}\\sub\\file.exe", false),
            ("{code:GetDir|a:b?}\\file.exe", false),
            ("{app}", false),
            ("{reg:HKLM\\X,Path|{pf}\\a?}\\file.exe", false),
            ("{param:x|{{a}\\b", false),
            ("{{app}\\a", true),
            ("{app", false),
            ("a}b\\c", true),
            ("\\\\server\\share", false),
            ("", true),
            ("\\", true),
            ("..\\a", true),
            ("{app}\\a.", true),
            ("{app}\\a?b", true),
            ("{app}\\con.txt", true),
        ] {
            assert_eq!(loses_name(name), expected, "{name}");
        }
    }

    #[test]
    fn no_name_is_the_short_one_that_windows_gives_another_file() {
        let expected = if cfg!(windows) {
            ["a/PROGRA_1.EXE", "a.b/c", "a.b/c_2"]
        } else {
            ["a/PROGRA~1.EXE", "a.b/c", "a.b/c~2"]
        };
        let mut names = Names::default();
        let given = ["a\\PROGRA~1.EXE", "a.b\\c", "a.b\\c"];
        for (name, expected) in given.into_iter().zip(expected) {
            let name = names.unique(safe_relative(name).into(), expected.as_bytes());
            assert_eq!(&*name, Path::new(expected));
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_name_is_in_memory_once() {
        let mut names = Names::default();
        let path: Arc<Path> = Path::new("x").into();
        let name = names.unique(path.clone(), b"1");
        for other in names.taken.keys().chain(names.next.keys()) {
            assert!(Arc::ptr_eq(other, &path));
        }
        assert!(Arc::ptr_eq(&name, &path) && Arc::ptr_eq(&normalized(&name), &path));
    }

    #[test]
    fn variants_get_numbers_and_repeats_share_one() {
        let mut names = Names::default();
        for (path, digest, expected) in [
            ("x.y", b"1", "x.y"),
            ("x.y~2", b"4", "x.y~2"),
            ("x.y", b"2", "x.y~3"),
            ("x.y", b"4", "x.y~2"),
            ("x.y", b"1", "x.y"),
            ("x.y", b"3", "x.y~4"),
        ] {
            let name = names.unique(Path::new(path).into(), digest);
            assert_eq!(&*name, Path::new(expected));
        }
    }

    #[cfg(unix)]
    #[test]
    fn links_are_followed_before_the_check() {
        use std::os::unix::fs::symlink;
        let name = format!("inno-unpack-links-{}", std::process::id());
        let base = std::env::temp_dir().join(name);
        fs::create_dir_all(base.join("out/real")).unwrap();
        symlink(&base, base.join("out/up")).unwrap();
        symlink("real", base.join("out/near")).unwrap();
        symlink("loop", base.join("out/loop")).unwrap();
        symlink(base.join("later"), base.join("out/dangling")).unwrap();
        symlink(base.join("out"), base.join("alias")).unwrap();
        fs::write(base.join("out/real/setup.exe"), b"").unwrap();
        let installer = base.join("alias/near/setup.exe");
        let mut root = Root::create(&base.join("alias"), &installer).unwrap();
        assert_eq!(root.path, base.canonicalize().unwrap().join("out"));
        let leaves = Some("leaves the output directory");
        let itself = Some("is the installer itself");
        for (path, expected) in [
            ("new/a", None),
            ("near/a", None),
            ("real/a", None),
            ("near/setup.exe", itself),
            ("real/setup.exe", itself),
            ("up/a", leaves),
            ("up", leaves),
            ("loop/a", leaves),
            ("dangling", leaves),
        ] {
            // The second time, the folders that exist are known.
            for _ in 0..2 {
                assert_eq!(root.refusal(Path::new(path)), expected, "{path}");
            }
        }
        fs::remove_dir_all(&base).unwrap();
    }

    #[test]
    fn globs_follow_fnmatch() {
        for (pattern, name, expected) in [
            ("*.e32", "{app}\\setup.e32", true),
            ("*.e32", "setup.e321", false),
            ("a*b*c", "axxbyyc", true),
            ("a*b*c", "axxbyy", false),
            ("[!a]?", "bc", true),
            ("[!a]?", "ac", false),
            ("[a-c]x", "bx", true),
            ("[]]", "]", true),
            ("[x", "[x", true),
            ("[a-]", "-", true),
            ("", "", true),
            ("**", "", true),
        ] {
            let chars: Vec<char> = pattern.chars().collect();
            let name: Vec<u32> = name.chars().map(u32::from).collect();
            let found = glob(&chars, name.iter().copied());
            assert_eq!(found, expected, "{pattern} {name:?}");
        }
        // Half of a pair is any character, but not the one that is shown in its place.
        for (pattern, expected) in [
            ("?", true),
            ("*", true),
            ("[!a]", true),
            ("\u{fffd}", false),
        ] {
            let chars: Vec<char> = pattern.chars().collect();
            assert_eq!(glob(&chars, [0xD800].into_iter()), expected, "{pattern}");
        }
        // A name is only read as far as the pattern needs.
        assert!(!glob(&['a'], std::iter::repeat(u32::from('b'))));
    }
}
