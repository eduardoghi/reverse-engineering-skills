//! The command line of Windows, which is one text that each program splits by itself.

const QUOTE: u16 = b'"' as u16;
const APOSTROPHE: u16 = b'\'' as u16;
const BACKSLASH: u16 = b'\\' as u16;
const AT: u16 = b'@' as u16;
const BLANKS: [u16; 2] = [b' ' as u16, b'\t' as u16];

/// What comes after the name of the program, exactly as the caller wrote it. The C runtime ends the
/// name at the first blank outside of quotes, and no backslash escapes a quote in it.
pub fn arguments(line: &[u16]) -> &[u16] {
    let mut quoted = false;
    let end = line.iter().position(|&unit| {
        quoted ^= unit == QUOTE;
        !quoted && BLANKS.contains(&unit)
    });
    let rest = end.and_then(|end| line.get(end..)).unwrap_or_default();
    let start = rest.iter().position(|unit| !BLANKS.contains(unit));
    start
        .and_then(|start| rest.get(start..))
        .unwrap_or_default()
}

/// The arguments in `rest` as the C runtime of Windows reads them. Blanks outside of quotes part them,
/// backslashes count only before a quote, where two give one and an odd one makes the quote a character,
/// and two quotes inside quotes give one.
pub fn split(rest: &[u16]) -> Vec<Vec<u16>> {
    let blank = |unit: &u16| BLANKS.contains(unit);
    let mut units = rest.iter().copied().peekable();
    let mut arguments = Vec::new();
    loop {
        while units.next_if(blank).is_some() {}
        if units.peek().is_none() {
            return arguments;
        }
        let (mut argument, mut quoted) = (Vec::new(), false);
        while units.peek().is_some_and(|unit| quoted || !blank(unit)) {
            let mut backslashes = 0;
            while units.next_if_eq(&BACKSLASH).is_some() {
                backslashes += 1;
            }
            if units.next_if_eq(&QUOTE).is_some() {
                argument.extend(std::iter::repeat_n(BACKSLASH, backslashes / 2));
                if backslashes % 2 == 1 || (quoted && units.next_if_eq(&QUOTE).is_some()) {
                    argument.push(QUOTE);
                } else {
                    quoted = !quoted;
                }
            } else {
                argument.extend(std::iter::repeat_n(BACKSLASH, backslashes));
                argument.extend(units.next_if(|unit| quoted || !blank(unit)));
            }
        }
        arguments.push(argument);
    }
}

/// The runtime that a bash.exe reads its command line with.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Runtime {
    Msys,
    Cygwin,
}

/// `argument` as the bash of `runtime` reads it back when its runtime was told noglob. It then only takes
/// off the pairs of quotes, so that no wildcard, brace, tilde or backslash means anything. MSYS2 has two
/// kinds of quotes there and Cygwin only one. None when it can't be written.
pub fn for_bash(argument: &[u16], runtime: Runtime) -> Option<Vec<u16>> {
    let has_quote = argument.contains(&QUOTE);
    if has_quote {
        // A word that starts with @ and has more than one pair of quotes is taken for the name of a file.
        if runtime == Runtime::Cygwin || argument.first() == Some(&AT) {
            return None;
        }
    }
    let mut word = Vec::with_capacity(argument.len() + 2);
    for run in argument.chunk_by(|a, b| (*a == QUOTE) == (*b == QUOTE)) {
        let around = if run.first() == Some(&QUOTE) {
            APOSTROPHE
        } else {
            QUOTE
        };
        word.push(around);
        word.extend_from_slice(run);
        word.push(around);
    }
    if word.is_empty() {
        word = vec![QUOTE, QUOTE];
    }
    Some(word)
}

#[cfg(test)]
mod tests {
    use super::{Runtime, arguments, for_bash, split};

    fn units(text: &str) -> Vec<u16> {
        text.encode_utf16().collect()
    }

    fn words(line: &str) -> Vec<String> {
        let found = split(&units(line));
        found
            .iter()
            .map(|word| String::from_utf16_lossy(word))
            .collect()
    }

    fn bash(argument: &str, runtime: Runtime) -> Option<String> {
        for_bash(&units(argument), runtime).map(|word| String::from_utf16_lossy(&word))
    }

    #[test]
    fn splits_as_the_c_runtime_of_windows_does() {
        for (line, expected) in [
            ("", &[][..]),
            (" \t ", &[]),
            ("a  b\tc ", &["a", "b", "c"]),
            (r#""a b" "" c"#, &["a b", "", "c"]),
            (r#"a\b c\"#, &[r"a\b", r"c\"]),
            (r#"a\\"b c" d\"e"#, &[r"a\b c", r#"d"e"#]),
            (r#""a""b" c"#, &[r#"a"b"#, "c"]),
            (r#""a b\\""#, &[r"a b\"]),
            (r#"a"b c"d"#, &["ab cd"]),
            (r#""un closed  "#, &["un closed  "]),
            ("a\nb é", &["a\nb", "é"]),
        ] {
            assert_eq!(words(line), expected, "{line}");
        }
    }

    #[test]
    fn writes_for_bash() {
        for runtime in [Runtime::Msys, Runtime::Cygwin] {
            for plain in [
                "a",
                "",
                "*.jar",
                "@app.jar",
                "a b\\",
                "{a,b} ~ 'x' ?[",
                "é 😀",
            ] {
                let expected = format!("\"{plain}\"");
                assert_eq!(bash(plain, runtime), Some(expected), "{plain}");
            }
        }
        for (argument, word) in [
            (r#"""#, r#"'"'"#),
            (r#"a"b"#, r#""a"'"'"b""#),
            (r#"""x"" y'"#, r#"'""'"x"'""'" y'""#),
        ] {
            assert_eq!(
                bash(argument, Runtime::Msys).as_deref(),
                Some(word),
                "{argument}"
            );
            assert_eq!(bash(argument, Runtime::Cygwin), None, "{argument}");
        }
        assert_eq!(bash(r#"@a"b"#, Runtime::Msys), None);
    }

    fn rest(line: &str) -> String {
        let units: Vec<u16> = line.encode_utf16().collect();
        String::from_utf16_lossy(arguments(&units))
    }

    #[test]
    fn nothing_after_the_name_changes() {
        for name in [
            "tool",
            r#""C:\a b\tool.exe""#,
            r#"C:\"a b"\tool.exe"#,
            r#""""#,
        ] {
            for tail in [
                "",
                "a",
                r#"a "" b"#,
                r#""a b\\" c\"#,
                r#""un closed"#,
                "a&b|c^d%e%!f!(g),;=<>",
                "é 漢 😀",
                "a\nb",
                "a  \t b ",
            ] {
                assert_eq!(rest(&format!("{name} {tail}")), tail, "{name} {tail}");
                assert_eq!(rest(&format!("{name}\t  {tail}")), tail, "{name} {tail}");
            }
        }
        assert_eq!(rest("tool"), "");
        assert_eq!(rest(""), "");
    }
}
