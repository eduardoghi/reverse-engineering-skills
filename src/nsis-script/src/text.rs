//! Text of the installer as it is printed.

use crate::common::is_printable;

/// A text with its unprintable characters escaped, and how many characters it has without the escapes.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Text {
    shown: String,
    characters: usize,
}

impl Text {
    pub fn shown(&self) -> &str {
        &self.shown
    }

    pub fn len(&self) -> usize {
        self.characters
    }

    pub fn is_empty(&self) -> bool {
        self.characters == 0
    }

    /// Adds a character. A surrogate that is alone is one too.
    pub fn push(&mut self, code: u32) {
        match char::from_u32(code) {
            Some(letter @ ' '..='~') => self.shown.push(letter),
            Some(letter) if is_printable(letter) => self.shown.push(letter),
            _ => {
                let (mark, digits) = if code > 0xffff {
                    ("\\U", 8)
                } else {
                    ("\\u", 4)
                };
                self.shown.push_str(mark);
                for digit in (0..digits).rev() {
                    self.shown
                        .extend(char::from_digit(code >> (4 * digit) & 15, 16));
                }
            }
        }
        self.characters += 1;
    }

    /// Puts a low surrogate after a high one, which is the last character.
    pub fn complete_pair(&mut self, high: u16, low: u16) {
        self.shown.truncate(self.shown.len() - "\\ud800".len());
        self.characters -= 1;
        self.push(0x1_0000 + (u32::from(high & 0x3ff) << 10) + u32::from(low & 0x3ff));
    }

    /// Adds printable text.
    pub fn push_str(&mut self, text: &str) {
        self.shown.push_str(text);
        self.characters += text.chars().count();
    }

    pub fn append(&mut self, other: &Text) {
        self.shown.push_str(&other.shown);
        self.characters += other.characters;
    }

    /// Takes off the percent signs that ReadEnvStr keeps around a name.
    pub fn strip_percent_signs(&mut self) {
        if self.characters > 2
            && let Some(name) = self.shown.strip_prefix('%')
            && let Some(name) = name.strip_suffix('%')
        {
            self.shown = name.to_owned();
            self.characters -= 2;
        }
    }
}

impl From<&str> for Text {
    fn from(text: &str) -> Self {
        let mut out = Text::default();
        out.push_str(text);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_character_counts_once_however_it_is_shown() {
        let mut text = Text::default();
        for code in [0x41, 0x5c, 0x1b, 0x202e, 0xd83d, 0x65e5, 0xe_0001] {
            text.push(code);
        }
        assert_eq!(text.shown(), "A\\\\u001b\\u202e\\ud83d日\\U000e0001");
        assert_eq!(text.len(), 7);
    }

    #[test]
    fn surrogates_only_join_when_told_to() {
        let mut text = Text::default();
        text.push(0xd83d);
        text.push(0xde00);
        text.push(0xd83d);
        text.complete_pair(0xd83d, 0xde00);
        assert_eq!((text.shown(), text.len()), ("\\ud83d\\ude00\u{1f600}", 3));
    }

    #[test]
    fn percent_signs_come_off_a_name_only() {
        for (from, to) in [
            ("%A%", "A"),
            ("%%", "%%"),
            ("%A", "%A"),
            ("A%", "A%"),
            ("%A%B%", "A%B"),
        ] {
            let mut text = Text::from(from);
            text.strip_percent_signs();
            assert_eq!(text, Text::from(to));
        }
    }
}
