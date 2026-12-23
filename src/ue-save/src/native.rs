//! Structs that Unreal writes as raw bytes instead of a property list.

use crate::common::float;
use crate::text::{date, push};

#[derive(Clone, Copy)]
pub enum Native {
    Guid,
    DateTime,
    Timespan,
    Color,
    Floats,
    Doubles,
    Ints,
}

/// By name and size. A UE5 save writes the vector types with doubles.
const STRUCTS: [(&str, u64, Native); 17] = [
    ("Guid", 16, Native::Guid),
    ("DateTime", 8, Native::DateTime),
    ("Timespan", 8, Native::Timespan),
    ("Vector", 12, Native::Floats),
    ("Vector", 24, Native::Doubles),
    ("Rotator", 12, Native::Floats),
    ("Rotator", 24, Native::Doubles),
    ("Vector2D", 8, Native::Floats),
    ("Vector2D", 16, Native::Doubles),
    ("Vector4", 16, Native::Floats),
    ("Vector4", 32, Native::Doubles),
    ("Quat", 16, Native::Floats),
    ("Quat", 32, Native::Doubles),
    ("LinearColor", 16, Native::Floats),
    ("Color", 4, Native::Color),
    ("IntPoint", 8, Native::Ints),
    ("IntVector", 12, Native::Ints),
];

impl Native {
    pub fn has(name: &str) -> bool {
        STRUCTS.iter().any(|entry| entry.0 == name)
    }

    pub fn find(name: &str, size: u64) -> Option<Self> {
        let mut entries = STRUCTS.iter();
        let entry = entries.find(|entry| entry.0 == name && entry.1 == size);
        entry.map(|entry| entry.2)
    }

    /// Appends the value in `raw`, which has the size that `find` was given.
    pub fn append(self, out: &mut String, raw: &[u8]) {
        match self {
            Self::Guid => guid(out, raw),
            Self::DateTime => {
                let ticks = i64::from_le_bytes(first(raw));
                if !date(out, ticks) {
                    push!(out, "{ticks} ticks, not a valid date");
                }
            }
            Self::Timespan => push!(out, "{}", i64::from_le_bytes(first(raw))),
            Self::Color => {
                // FColor keeps its bytes as B, G, R, A, and Unreal prints it as FColor::ToString.
                let [b, g, r, a] = first(raw);
                push!(out, "(R={r},G={g},B={b},A={a})");
            }
            Self::Floats => tuple(out, raw, |out, n| float(out, f32::from_le_bytes(n).into())),
            Self::Doubles => tuple(out, raw, |out, n| float(out, f64::from_le_bytes(n))),
            Self::Ints => tuple(out, raw, |out, n| push!(out, "{}", i32::from_le_bytes(n))),
        }
    }
}

/// An FGuid as Unreal prints it by default, its four 32-bit words in 8 uppercase hex digits each.
pub fn guid(out: &mut String, raw: &[u8]) {
    for &word in raw.as_chunks().0 {
        push!(out, "{:08X}", u32::from_le_bytes(word));
    }
}

fn first<const N: usize>(raw: &[u8]) -> [u8; N] {
    raw.first_chunk().copied().unwrap_or([0; N])
}

fn tuple<const N: usize>(out: &mut String, raw: &[u8], number: impl Fn(&mut String, [u8; N])) {
    for (index, &bytes) in raw.as_chunks().0.iter().enumerate() {
        out.push_str(if index == 0 { "(" } else { ", " });
        number(out, bytes);
    }
    out.push(')');
}
