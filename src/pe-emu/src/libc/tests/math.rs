//! `errno` and the special values of the math functions, which differ between the runtimes and, on x86, between the
//! widths. The expected values are those of the Windows DLL named in each call.

use super::*;

const MSVCR90: &str = "msvcr90.dll";
const MSVCR110: &str = "msvcr110.dll";
const MSVCR120: &str = "msvcr120.dll";

const INF: f64 = f64::INFINITY;
const NAN: f64 = f64::NAN;

/// What a function returns and the `errno` it leaves.
fn ask(pointer: usize, dll: &str, name: &str, values: &[f64]) -> (f64, u32) {
    let mut mock = Mock::new(pointer);
    mock.floats = values.to_vec();
    let result = match mock.run(dll, name, &[]) {
        Ok(Value::F64(value)) => value,
        Ok(Value::F32(value)) => value.into(),
        other => panic!("{name} returned {other:?}"),
    };
    (result, mock.errno())
}

#[track_caller]
fn assert_ask(pointer: usize, dll: &str, name: &str, values: &[f64], expected: (f64, u32)) {
    let (result, errno) = ask(pointer, dll, name, values);
    let same = if expected.0.is_nan() {
        result.is_nan()
    } else {
        result.to_bits() == expected.0.to_bits()
    };
    assert!(
        same && errno == expected.1,
        "{dll} {name}{values:?} with {pointer} byte pointers gave {result} and {errno}"
    );
}

#[test]
fn errno_says_that_an_argument_or_a_result_is_out_of_range() {
    for pointer in BOTH {
        for dll in [MSVCRT, MSVCR90, MSVCR120, UCRT] {
            for (name, values, expected) in [
                ("pow", &[10.0, 400.0][..], (INF, 34)),
                ("pow", &[0.0, -1.0][..], (INF, 34)),
                ("pow", &[-8.0, 0.5][..], (NAN, 33)),
                ("sqrt", &[-1.0][..], (NAN, 33)),
                ("log", &[0.0][..], (-INF, 34)),
                ("log", &[-1.0][..], (NAN, 33)),
                ("exp", &[1000.0][..], (INF, 34)),
                ("exp", &[INF][..], (INF, 0)),
                ("exp", &[-1000.0][..], (0.0, 0)),
                ("acos", &[2.0][..], (NAN, 33)),
                ("sin", &[INF][..], (NAN, 33)),
                ("fmod", &[1.0, 0.0][..], (NAN, 33)),
                ("sqrt", &[4.0][..], (2.0, 0)),
            ] {
                assert_ask(pointer, dll, name, values, expected);
            }
        }
        // A NaN argument is an error only before the universal CRT
        for name in ["sqrt", "exp", "floor", "fabs"] {
            assert_ask(pointer, MSVCRT, name, &[NAN], (NAN, 33));
            assert_ask(pointer, UCRT, name, &[NAN], (NAN, 0));
        }
        assert_ask(pointer, MSVCR120, "round", &[NAN], (NAN, 0));
    }
}

#[test]
fn the_older_x86_runtimes_refuse_what_the_processor_would_answer() {
    for dll in [MSVCRT, MSVCR90, MSVCR120] {
        for (y, x) in [(INF, INF), (-INF, INF), (INF, -INF)] {
            assert_ask(4, dll, "atan2", &[y, x], (NAN, 33));
        }
        for x in [1.5, -0.0] {
            assert_ask(4, dll, "fmod", &[x, INF], (NAN, 33));
        }
        assert_ask(4, dll, "fmod", &[-0.0, 3.0], (0.0, 0));
        assert_ask(4, dll, "pow", &[NAN, 0.0], (NAN, 33));
        assert_ask(4, dll, "pow", &[1.0, NAN], (NAN, 33));
    }
    for base in [1.0, -1.0] {
        assert_ask(4, MSVCRT, "pow", &[base, -INF], (NAN, 33));
        assert_ask(4, MSVCRT, "pow", &[base, INF], (1.0, 0));
        for dll in [MSVCR90, MSVCR120] {
            for exponent in [INF, -INF] {
                assert_ask(4, dll, "pow", &[base, exponent], (1.0, 33));
            }
        }
    }
    assert_ask(4, MSVCRT, "pow", &[0.0, -INF], (INF, 0));
    // The universal CRT and every x64 runtime here but one answer them
    for (pointer, dll) in [
        (4, UCRT),
        (8, UCRT),
        (8, MSVCRT),
        (8, MSVCR110),
        (8, MSVCR120),
    ] {
        assert_ask(
            pointer,
            dll,
            "atan2",
            &[INF, INF],
            (std::f64::consts::FRAC_PI_4, 0),
        );
        assert_ask(pointer, dll, "fmod", &[1.5, INF], (1.5, 0));
        assert_ask(pointer, dll, "fmod", &[-0.0, 3.0], (-0.0, 0));
        assert_ask(pointer, dll, "pow", &[1.0, -INF], (1.0, 0));
        assert_ask(pointer, dll, "pow", &[NAN, 0.0], (1.0, 0));
    }
    assert_ask(8, MSVCR90, "fmod", &[1.5, INF], (NAN, 33));
}

#[test]
fn the_ends_of_a_power_and_of_an_exponential_in_x64() {
    for base in [0.0, -0.0] {
        assert_ask(8, MSVCRT, "pow", &[base, -INF], (INF, 34));
        assert_ask(8, MSVCR90, "pow", &[base, -INF], (INF, 34));
        assert_ask(8, MSVCR110, "pow", &[base, -INF], (INF, 34));
        assert_ask(8, MSVCR120, "pow", &[base, -INF], (INF, 0));
        assert_ask(8, UCRT, "pow", &[base, -INF], (INF, 0));
    }
    // 2^-1477.31 is the last one above e^-1024
    for (base, exponent, result, errno) in [
        (2.0, -1074.0, 5e-324, 0),
        (2.0, -1076.0, 0.0, 34),
        (-3.0, -745.0, -0.0, 34),
        (0.5, 1477.31, 0.0, 34),
        (0.5, 1477.33, 0.0, 0),
        (2.0, -INF, 0.0, 0),
        (INF, -1.0, 0.0, 0),
        (0.0, 2.0, 0.0, 0),
    ] {
        assert_ask(8, UCRT, "pow", &[base, exponent], (result, errno));
        for (pointer, dll) in [(4, UCRT), (8, MSVCRT), (8, MSVCR120)] {
            assert_ask(pointer, dll, "pow", &[base, exponent], (result, 0));
        }
    }
    for dll in [MSVCRT, MSVCR90, MSVCR120] {
        assert_ask(8, dll, "powf", &[-1.0, -INF], (-1.0, 0));
        assert_ask(8, dll, "powf", &[-1.0, INF], (1.0, 0));
    }
    assert_ask(8, UCRT, "powf", &[-1.0, -INF], (1.0, 0));
    assert_ask(8, MSVCR120, "expf", &[-INF], (-INF, 0));
    for dll in [MSVCRT, MSVCR90, UCRT] {
        assert_ask(8, dll, "expf", &[-INF], (0.0, 0));
    }
}

#[test]
fn the_nan_of_a_remainder_has_the_sign_that_each_runtime_gives() {
    for (x, y) in [(1.0, 0.0), (-1.0, 0.0), (INF, 2.0), (-INF, 2.0)] {
        let negative = |pointer, dll| ask(pointer, dll, "fmod", &[x, y]).0.is_sign_negative();
        for (pointer, dll) in [(4, MSVCRT), (4, UCRT), (8, MSVCRT), (8, MSVCR120)] {
            assert!(negative(pointer, dll), "{dll} {pointer} {x} {y}");
        }
        assert_eq!(negative(8, UCRT), x == -INF, "{x} {y}");
    }
}

#[test]
fn the_x87_makes_a_nan_quiet_in_a_power() {
    let bits = |high: u64| f64::from_bits(high << 48 | 1);
    for (signaling, quiet) in [(0x7FF0, 0x7FF8), (0xFFF4, 0xFFFC), (0x7FFC, 0x7FFC)] {
        for values in [[bits(signaling), 2.0], [2.0, bits(signaling)]] {
            for dll in [MSVCRT, MSVCR120] {
                let (result, errno) = ask(4, dll, "pow", &values);
                assert_eq!((result.to_bits(), errno), (bits(quiet).to_bits(), 33));
            }
        }
    }
}

#[test]
fn the_single_precision_power_sets_errno_as_each_runtime_does() {
    // The x86 universal CRT computes in double, where this one still fits
    assert_ask(4, UCRT, "powf", &[0.5, -200.0], (INF, 0));
    assert_ask(8, UCRT, "powf", &[0.5, -200.0], (INF, 34));
    for pointer in BOTH {
        assert_ask(pointer, UCRT, "powf", &[0.0, -1.0], (INF, 34));
    }
    // The pole at zero counts for an infinite exponent too, and an infinity that comes from another doesn't
    for (dll, pole) in [(MSVCRT, 34), (MSVCR90, 34), (MSVCR120, 34), (UCRT, 0)] {
        assert_ask(8, dll, "powf", &[0.0, -INF], (INF, pole));
        for (base, exponent) in [(2.0, INF), (INF, 2.0), (0.5, -INF)] {
            for name in ["pow", "powf"] {
                assert_ask(8, dll, name, &[base, exponent], (INF, 0));
            }
        }
    }
    assert_ask(8, MSVCR120, "powf", &[NAN, 2.0], (NAN, 0));
    assert_ask(8, MSVCRT, "powf", &[NAN, 2.0], (NAN, 33));
}

#[test]
fn an_infinite_dividend_in_single_precision_is_an_error_even_beside_a_nan() {
    for dll in [MSVCRT, MSVCR90, MSVCR120, UCRT] {
        for x in [INF, -INF] {
            assert_ask(8, dll, "fmodf", &[x, NAN], (NAN, 33));
        }
    }
    assert_ask(8, UCRT, "fmodf", &[1.0, NAN], (NAN, 0));
}

#[test]
fn a_comparison_gives_the_sign_or_the_difference_as_each_runtime_does() {
    // x86 and then x64
    for (dll, name, expected) in [
        (MSVCRT, "_stricmp", [-1, -2]),
        (MSVCR90, "_stricmp", [-2, -2]),
        (UCRT, "_stricmp", [-2, -2]),
        (MSVCRT, "_strnicmp", [-1, -2]),
        (UCRT, "_strnicmp", [-1, -2]),
        (MSVCRT, "strncmp", [-2, -1]),
        (MSVCR90, "strncmp", [-2, -1]),
        (MSVCR110, "strncmp", [-2, -1]),
        (MSVCR120, "strncmp", [-1, -1]),
        (UCRT, "strncmp", [-1, -1]),
        (MSVCRT, "strcmp", [-1, -1]),
    ] {
        for (pointer, expected) in BOTH.into_iter().zip(expected) {
            let mut mock = Mock::new(pointer);
            let (a, c) = (mock.string("a"), mock.string("c"));
            let result = mock.signed(dll, name, &[a, c, 1]);
            assert_eq!(result, expected, "{dll} {name} {pointer}");
        }
    }
}
