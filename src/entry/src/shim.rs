//! The text of the .shim that Scoop puts beside each of its shims, which says what the shim starts.

/// Such a file has a line or two, so a much longer one is something else.
pub const LIMIT: usize = 64 * 1024;

/// The bash.exe that the text of a bash.shim names by its whole path on a drive. None when it also has
/// arguments for it, which the shim would pass and this program wouldn't.
pub fn bash(text: &str) -> Option<&str> {
    if text.len() > LIMIT {
        return None;
    }
    let mut path = None;
    for line in text.trim_start_matches('\u{feff}').lines() {
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        match key.trim() {
            "args" => return None,
            "path" if path.is_some() => return None,
            "path" => path = Some(value.trim()),
            _ => {}
        }
    }
    let path = path?;
    let path = path
        .strip_prefix('"')
        .and_then(|inner| inner.strip_suffix('"'))
        .unwrap_or(path);
    let on_a_drive =
        matches!(path.as_bytes(), [letter, b':', b'\\' | b'/', ..] if letter.is_ascii_alphabetic());
    let name = path.rsplit(['\\', '/']).next()?;
    (on_a_drive && name.eq_ignore_ascii_case("bash.exe") && !path.contains('"')).then_some(path)
}

#[cfg(test)]
mod tests {
    use super::{LIMIT, bash};

    #[test]
    fn reads_the_path_of_a_shim() {
        let git = r"C:\Users\a b\scoop\apps\git\current\bin\bash.exe";
        for text in [
            format!("path = \"{git}\"\r\n"),
            format!("path = {git}\n"),
            format!("\u{feff}path=\"{git}\""),
            format!("# x\npath = \"{git}\"\nother = 1\n"),
        ] {
            assert_eq!(bash(&text), Some(git), "{text:?}");
        }
        for path in ["c:/git/bin/bash.exe", r"D:\BASH.EXE"] {
            assert_eq!(bash(&format!("path = {path}")), Some(path), "{path}");
        }
    }

    #[test]
    fn takes_nothing_else() {
        for path in [
            "",
            "bash.exe",
            r"git\bin\bash.exe",
            r"\git\bin\bash.exe",
            r"C:bash.exe",
            r"\\server\share\bin\bash.exe",
            r"\\?\C:\git\bin\bash.exe",
            r"C:\git\bin\sh.exe",
            r"C:\git\bin\bash.exe.bat",
            r"C:\git\bash.exe\",
            r#"C:\git\bin\bash.exe" --login ""#,
        ] {
            assert_eq!(bash(&format!("path = \"{path}\"")), None, "{path:?}");
        }
        let git = r"C:\git\bin\bash.exe";
        for text in [
            String::new(),
            "args = -l".into(),
            format!("path = {git}\nargs = --login\n"),
            format!("args =\npath = {git}\n"),
            format!("path = {git}\npath = {git}\n"),
            format!("path = {git}\n{}", "#".repeat(LIMIT)),
        ] {
            assert_eq!(bash(&text), None, "{:?}", text.get(..60));
        }
    }
}
