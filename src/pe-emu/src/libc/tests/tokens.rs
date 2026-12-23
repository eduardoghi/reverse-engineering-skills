//! `strtok` and its kin, with the results of the Windows DLL named in each call.

use super::*;

/// Calls a tokenizer once for each set of separators, the first time with the text, and returns the tokens.
fn tokens(mock: &mut Mock, dll: &str, name: &str, text: u64, sets: &[&str]) -> Vec<String> {
    let width = if name.starts_with("wcs") { 2 } else { 1 };
    let with_context = name.ends_with("_s") || name == "wcstok" && dll == UCRT;
    let context = mock.put(&[0; 8]);
    let mut found = Vec::new();
    for (call, set) in sets.iter().enumerate() {
        let separators = mock.text(width, set);
        let mut args = vec![if call == 0 { text } else { 0 }, separators];
        if with_context {
            args.push(context);
        }
        let at = mock.value(dll, name, &args);
        if at == 0 {
            found.push("-".into());
            continue;
        }
        let mut length = 0;
        while mock
            .get(at + length * width as u64, width)
            .iter()
            .any(|&b| b != 0)
        {
            length += 1;
        }
        found.push(mock.characters(at, width, length as usize));
    }
    found
}

#[test]
fn a_string_is_cut_one_token_at_a_call() {
    for pointer in BOTH {
        for (dll, name, width) in [
            (MSVCRT, "strtok", 1),
            (UCRT, "strtok", 1),
            (UCRT, "strtok_s", 1),
            (MSVCRT, "wcstok", 2),
            (MSVCR, "wcstok", 2),
            (UCRT, "wcstok", 2),
            (UCRT, "wcstok_s", 2),
        ] {
            let mut mock = Mock::new(pointer);
            let text = mock.text(width, ",,ab,cd;e,,");
            let sets = [",", ";", ",", ",", ","];
            let found = tokens(&mut mock, dll, name, text, &sets);
            assert_eq!(found, ["ab", "cd", "e", "-", "-"], "{dll} {name} {pointer}");
            // A NUL takes the place of each separator that ends a token
            assert_eq!(
                mock.characters(text, width, 11),
                ",,ab\0cd\0e\0,",
                "{dll} {name}"
            );
        }
    }
}

#[test]
fn the_universal_wcstok_without_a_context_keeps_the_place_for_the_thread() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let (text, separator) = (mock.wide("a b"), mock.wide(" "));
        for (from, found) in [(text, text), (0, text + 4), (0, 0)] {
            assert_eq!(mock.value(UCRT, "wcstok", &[from, separator, 0]), found);
        }
    }
}

#[test]
fn each_function_keeps_its_own_place_in_the_bytes_of_the_harness() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let (narrow, wide) = (mock.string("a b"), mock.wide("c d"));
        let separator = mock.string(" ");
        let wide_separator = mock.wide(" ");
        let (first, other) = (
            mock.value(MSVCRT, "strtok", &[narrow, separator]),
            mock.value(MSVCRT, "wcstok", &[wide, wide_separator]),
        );
        assert_eq!((first, other), (narrow, wide));
        assert_eq!(mock.value(MSVCRT, "strtok", &[0, separator]), narrow + 2);
        assert_eq!(mock.value(MSVCRT, "wcstok", &[0, wide_separator]), wide + 4);
        // Both are in the first 0x100 bytes, which a snapshot covers, past the slots of `win32`
        assert!(mock.seed[..40].iter().all(|&byte| byte == 0));
        assert!(mock.seed[40..56].iter().any(|&byte| byte != 0));
    }
}

#[test]
fn a_tokenizer_says_why_it_has_nothing_to_read() {
    for pointer in BOTH {
        let mut mock = Mock::new(pointer);
        let separator = mock.string(",");
        let why = mock.refusal(MSVCRT, "strtok", &[0, separator]);
        assert!(why.contains("none yet"), "{why}");
        let context = mock.put(&[0; 8]);
        for args in [[0, separator, context], [separator, 0, context]] {
            assert!(mock.refusal(UCRT, "strtok_s", &args).contains("NULL"));
            assert_eq!(mock.errno(), 22);
            // `msvcrt.dll` reports it and goes on
            assert_eq!(mock.value(MSVCRT, "strtok_s", &args), 0);
            assert_eq!(mock.errno(), 22);
        }
    }
}
