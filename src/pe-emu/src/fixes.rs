//! What runs in place of the instructions that Unicorn gets wrong without any sign of it.
//!
//! It works out the x87 functions with 53 bits, so these run on the processor of this machine. A few on integers and on
//! text are worked out here. The rest stops the run.

use std::result::Result as Outcome;

use iced_x86::{Code, CpuidFeature, EncodingKind, Instruction, Mnemonic, OpKind, Register};
use unicorn_engine::{RegisterX86 as Reg, uc_error};

use crate::emu::Emu;
use crate::native;
use crate::run::{Access, Trouble, general, vectors};
use crate::{Error, Result};

/// The number of the register at the top of the x87 stack, in the status word.
const TOP: u64 = 7 << 11;

const CARRY: u64 = 1;
const PARITY: u64 = 1 << 2;
const AUXILIARY: u64 = 1 << 4;
const ZERO: u64 = 1 << 6;
const SIGN: u64 = 1 << 7;
const OVERFLOW: u64 = 1 << 11;

/// Who runs an instruction.
#[derive(Clone, Copy, PartialEq)]
enum Runner {
    Unicorn,
    /// The processor of this machine, with the x87 registers of the emulated one.
    Native,
    Bits,
    Pairs,
    Text,
    Nobody,
}

fn runner(i: &Instruction) -> Runner {
    // Unicorn forgets the byte that comes after an address that counts from the next instruction
    let misplaced = i.is_ip_rel_memory_operand();
    match i.code() {
        // It runs some that no processor has, and lets every program use the ports
        _ if i.is_invalid() || i.is_privileged() => Runner::Nobody,
        code if native::is_function(code) => Runner::Native,
        // It takes them for a `mov`, and its processor doesn't have them
        Code::Xbegin_rel16 | Code::Xbegin_rel32 | Code::Xabort_imm8 => Runner::Nobody,
        // It gets their registers or their length wrong, and its processor doesn't have them
        Code::Extrq_xmm_imm8_imm8
        | Code::Extrq_xmm_xmm
        | Code::Insertq_xmm_xmm_imm8_imm8
        | Code::Insertq_xmm_xmm => Runner::Nobody,
        Code::VEX_Blsi_r32_rm32
        | Code::VEX_Blsi_r64_rm64
        | Code::VEX_Bextr_r32_rm32_r32
        | Code::VEX_Bextr_r64_rm64_r64
        | Code::VEX_Bzhi_r32_rm32_r32
        | Code::VEX_Bzhi_r64_rm64_r64
        | Code::VEX_Pdep_r32_r32_rm32 => Runner::Bits,
        Code::VEX_Rorx_r32_rm32_imm8 | Code::VEX_Rorx_r64_rm64_imm8 if misplaced => Runner::Bits,
        Code::Shld_rm16_r16_imm8
        | Code::Shld_rm32_r32_imm8
        | Code::Shld_rm64_r64_imm8
        | Code::Shrd_rm16_r16_imm8
        | Code::Shrd_rm32_r32_imm8
        | Code::Shrd_rm64_r64_imm8
            if misplaced =>
        {
            Runner::Nobody
        }
        // It writes the first half of the result over the operand of the other half
        Code::Phaddw_mm_mmm64
        | Code::Phaddw_xmm_xmmm128
        | Code::Phaddd_mm_mmm64
        | Code::Phaddd_xmm_xmmm128
        | Code::Phaddsw_mm_mmm64
        | Code::Phaddsw_xmm_xmmm128
        | Code::Phsubw_mm_mmm64
        | Code::Phsubw_xmm_xmmm128
        | Code::Phsubd_mm_mmm64
        | Code::Phsubd_xmm_xmmm128
        | Code::Phsubsw_mm_mmm64
        | Code::Phsubsw_xmm_xmmm128
            if i.op0_register() == i.op1_register() =>
        {
            Runner::Pairs
        }
        Code::Pcmpestri_xmm_xmmm128_imm8
        | Code::Pcmpestri64_xmm_xmmm128_imm8
        | Code::Pcmpestrm_xmm_xmmm128_imm8
        | Code::Pcmpestrm64_xmm_xmmm128_imm8 => Runner::Text,
        // Looking for a text inside another one
        Code::Pcmpistri_xmm_xmmm128_imm8 | Code::Pcmpistrm_xmm_xmmm128_imm8
            if i.immediate8() & 0xC == 0xC =>
        {
            Runner::Text
        }
        _ if matches!(i.encoding(), EncodingKind::Legacy | EncodingKind::D3NOW) => Runner::Unicorn,
        // The rest of the ones on general registers is right, and AVX runs as if it was SSE
        _ => {
            let mut features = i.cpuid_features().iter();
            if features.all(|f| matches!(f, CpuidFeature::BMI1 | CpuidFeature::BMI2)) {
                Runner::Unicorn
            } else {
                Runner::Nobody
            }
        }
    }
}

/// Whether Unicorn gives a wrong result for an instruction.
pub(crate) fn is_wrong(i: &Instruction) -> bool {
    runner(i) != Runner::Unicorn
}

fn registers_failed(e: uc_error) -> Error {
    Error::Refused(format!("the registers can't be used, {e:?}"))
}

impl Emu {
    /// Runs an instruction that Unicorn gets wrong, and leaves the program counter where it is. When it can't run,
    /// the answer is the reason.
    pub(crate) fn run_here(&mut self, i: &Instruction) -> Result<Outcome<(), Trouble>> {
        match runner(i) {
            Runner::Native if native::run(&mut self.uc, i.code()).map_err(registers_failed)? => {
                Ok(Ok(()))
            }
            Runner::Bits => self.run_bits(i),
            Runner::Pairs => self.run_pairs(i).map(Ok).map_err(registers_failed),
            Runner::Text => self.run_text(i),
            _ => Ok(Err(Trouble::Wrong(i.ip()))),
        }
    }

    /// A general register of 32 or 64 bits.
    fn general(&self, register: Register) -> u64 {
        let all = general(self.x64).get(register.number());
        let value = all.map_or(0, |reg| self.uc.reg_read(*reg).unwrap_or(0));
        if register.is_gpr64() {
            value
        } else {
            value & 0xFFFF_FFFF
        }
    }

    fn set_general(&mut self, register: Register, value: u64) -> Result<()> {
        let all = general(self.x64).get(register.number());
        all.map_or(Ok(()), |reg| self.uc.reg_write(*reg, value))
            .map_err(registers_failed)
    }

    fn set_flags(&mut self, mask: u64, value: u64) -> Result<()> {
        let flags = self.uc.reg_read(Reg::EFLAGS).map_err(registers_failed)?;
        self.uc
            .reg_write(Reg::EFLAGS, flags & !mask | value)
            .map_err(registers_failed)
    }

    /// Reads the operand of an instruction that is in memory.
    fn load(&mut self, i: &Instruction, operand: u32, into: &mut [u8]) -> Outcome<(), Trouble> {
        let value = |register: Register, _, _| {
            Some(match register {
                Register::FS if !self.x64 => self.teb(),
                Register::GS if self.x64 => self.teb(),
                segment if segment.is_segment_register() => 0,
                register => self.general(register),
            })
        };
        let at = i.virtual_address(operand, 0, value).unwrap_or(0);
        let at = if self.x64 { at } else { at & 0xFFFF_FFFF };
        self.uc.get_data().read(at, into.len());
        self.fetch(at, into).map_err(|_| Trouble::Access {
            kind: Access::Read,
            at,
            size: into.len(),
        })
    }

    fn run_bits(&mut self, i: &Instruction) -> Result<Outcome<(), Trouble>> {
        let bits = if i.op0_register().is_gpr64() { 64 } else { 32 };
        let mut operands = [0; 2];
        for (operand, value) in (1..i.op_count()).zip(&mut operands) {
            *value = match i.op_kind(operand) {
                OpKind::Register => self.general(i.op_register(operand)),
                OpKind::Memory => {
                    let mut raw = [0; 8];
                    if let Err(why) = self.load(i, operand, &mut raw[..bits as usize / 8]) {
                        return Ok(Err(why));
                    }
                    u64::from_le_bytes(raw)
                }
                _ => i.immediate8().into(),
            };
        }
        let (value, carry) = on_bits(i.mnemonic(), operands, bits);
        self.set_general(i.op0_register(), value)?;
        if let Some(carry) = carry {
            let flags =
                flag(carry, CARRY) | flag(value == 0, ZERO) | flag(value >> (bits - 1) == 1, SIGN);
            self.set_flags(CARRY | ZERO | SIGN | OVERFLOW, flags)?;
        }
        Ok(Ok(()))
    }

    fn run_pairs(&mut self, i: &Instruction) -> Outcome<(), uc_error> {
        let register = i.op0_register();
        let (all, size) = if register.is_mm() {
            // Any instruction of MMX does this to the x87 stack, whose registers then have the same numbers
            let status = self.uc.reg_read(Reg::FPSW)?;
            self.uc.reg_write(Reg::FPSW, status & !TOP)?;
            self.uc.reg_write(Reg::FPTAG, 0)?;
            (&native::STACK[..], 8)
        } else {
            (vectors(self.x64), 16)
        };
        let place = *all.get(register.number()).ok_or(uc_error::ARG)?;
        let mut raw = self.uc.reg_read_long(place)?;
        let half = on_pairs(i.mnemonic(), &raw[..size]);
        raw[..size].copy_from_slice(&half.repeat(2));
        self.uc.reg_write_long(place, &raw)
    }

    fn run_text(&mut self, i: &Instruction) -> Result<Outcome<(), Trouble>> {
        let vector = |register: Register| -> Result<[u8; 16]> {
            let register = vectors(self.x64).get(register.number());
            let raw = register.and_then(|reg| self.uc.reg_read_long(*reg).ok());
            let raw = raw.and_then(|raw| raw.first_chunk().copied());
            raw.ok_or_else(|| registers_failed(uc_error::ARG))
        };
        let first = vector(i.op0_register())?;
        let mut second = [0; 16];
        if i.op1_kind() == OpKind::Register {
            second = vector(i.op1_register())?;
        } else if let Err(why) = self.load(i, 1, &mut second) {
            return Ok(Err(why));
        }
        let lengths = match i.mnemonic() {
            Mnemonic::Pcmpistri | Mnemonic::Pcmpistrm => None,
            Mnemonic::Pcmpestri64 | Mnemonic::Pcmpestrm64 => Some(
                [Register::RAX, Register::RDX]
                    .map(|r| self.general(r).cast_signed().unsigned_abs()),
            ),
            _ => Some(
                [Register::EAX, Register::EDX]
                    .map(|r| (self.general(r) as i32).unsigned_abs().into()),
            ),
        };
        let mode = i.immediate8();
        let found = compare(&first, &second, lengths, mode);
        let index = matches!(
            i.mnemonic(),
            Mnemonic::Pcmpistri | Mnemonic::Pcmpestri | Mnemonic::Pcmpestri64
        );
        if index {
            self.set_general(Register::ECX, found.index(mode))?;
        } else {
            self.uc
                .reg_write_long(Reg::XMM0, &found.mask(mode))
                .map_err(registers_failed)?;
        }
        let flags = flag(found.hits != 0, CARRY)
            | flag(found.ends[1], ZERO)
            | flag(found.ends[0], SIGN)
            | flag(found.hits & 1 == 1, OVERFLOW);
        let every = CARRY | PARITY | AUXILIARY | ZERO | SIGN | OVERFLOW;
        self.set_flags(every, flags)?;
        Ok(Ok(()))
    }
}

fn flag(on: bool, flag: u64) -> u64 {
    if on { flag } else { 0 }
}

/// The result of an instruction on general registers, and the carry of the ones that set the flags.
fn on_bits(mnemonic: Mnemonic, [a, b]: [u64; 2], bits: u32) -> (u64, Option<bool>) {
    let lowest = |count: u64| {
        u64::MAX
            .checked_shl(count as u32)
            .map_or(u64::MAX, |high| !high)
    };
    match mnemonic {
        Mnemonic::Blsi => (a.isolate_lowest_one(), Some(a != 0)),
        Mnemonic::Bzhi => {
            let count = b & 0xFF;
            (a & lowest(count), Some(count >= bits.into()))
        }
        Mnemonic::Bextr => {
            let (start, count) = (b & 0xFF, b >> 8 & 0xFF);
            let from = a.checked_shr(start as u32).unwrap_or(0);
            (from & lowest(count), Some(false))
        }
        Mnemonic::Pdep => {
            let places = (0..bits).filter(|place| b >> place & 1 == 1);
            let placed = places.enumerate().map(|(n, place)| (a >> n & 1) << place);
            (placed.sum(), None)
        }
        // rorx
        _ if bits == 64 => (a.rotate_right(b as u32), None),
        _ => ((a as u32).rotate_right(b as u32).into(), None),
    }
}

/// The sum or the difference of the two numbers in each pair of a register.
fn on_pairs(mnemonic: Mnemonic, raw: &[u8]) -> Vec<u8> {
    if matches!(mnemonic, Mnemonic::Phaddd | Mnemonic::Phsubd) {
        let (numbers, _) = raw.as_chunks::<4>();
        let (pairs, _) = numbers.as_chunks::<2>();
        let results = pairs.iter().map(|pair| {
            let [a, b] = pair.map(u32::from_le_bytes);
            match mnemonic {
                Mnemonic::Phaddd => a.wrapping_add(b),
                _ => a.wrapping_sub(b),
            }
        });
        return results.flat_map(u32::to_le_bytes).collect();
    }
    let (numbers, _) = raw.as_chunks::<2>();
    let (pairs, _) = numbers.as_chunks::<2>();
    let results = pairs.iter().map(|pair| {
        let [a, b] = pair.map(i16::from_le_bytes);
        match mnemonic {
            Mnemonic::Phaddw => a.wrapping_add(b),
            Mnemonic::Phaddsw => a.saturating_add(b),
            Mnemonic::Phsubw => a.wrapping_sub(b),
            _ => a.saturating_sub(b),
        }
    });
    results.flat_map(i16::to_le_bytes).collect()
}

/// What a comparison of two texts of SSE4.2 found.
struct Found {
    /// One bit for each character of the second text.
    hits: u32,
    /// Whether each text ends inside its register.
    ends: [bool; 2],
}

/// Characters in a register, by the kind of comparison.
fn count(mode: u8) -> usize {
    if mode & 1 == 0 { 16 } else { 8 }
}

impl Found {
    fn index(&self, mode: u8) -> u64 {
        match self.hits {
            0 => count(mode) as u64,
            hits if mode & 0x40 == 0 => hits.trailing_zeros().into(),
            hits => hits.ilog2().into(),
        }
    }

    fn mask(&self, mode: u8) -> [u8; 16] {
        let mut mask = [0; 16];
        if mode & 0x40 == 0 {
            mask[..4].copy_from_slice(&self.hits.to_le_bytes());
            return mask;
        }
        let width = 16 / count(mode);
        for (n, character) in mask.chunks_mut(width).enumerate() {
            character.fill(if self.hits >> n & 1 == 1 { 0xFF } else { 0 });
        }
        mask
    }
}

/// Compares two texts as `pcmpistri` and the ones like it do. Without its length, a text goes up to the first zero.
fn compare(first: &[u8; 16], second: &[u8; 16], lengths: Option<[u64; 2]>, mode: u8) -> Found {
    let count = count(mode);
    let characters = |raw: &[u8; 16]| -> Vec<i32> {
        let wide = raw.as_chunks().0.iter().copied();
        match mode & 3 {
            0 => raw.iter().map(|c| i32::from(*c)).collect(),
            1 => wide.map(|c| u16::from_le_bytes(c).into()).collect(),
            2 => raw.iter().map(|c| i32::from(c.cast_signed())).collect(),
            _ => wide.map(|c| i16::from_le_bytes(c).into()).collect(),
        }
    };
    let (mut first, mut second) = (characters(first), characters(second));
    for (index, text) in [&mut first, &mut second].into_iter().enumerate() {
        let length = match lengths {
            Some(lengths) => usize::try_from(lengths[index]).unwrap_or(count),
            None => text.iter().position(|c| *c == 0).unwrap_or(count),
        };
        text.truncate(length);
    }
    let hit = |at: &usize| match (mode >> 2 & 3, second.get(*at)) {
        // One of the characters of the first text
        (0, Some(c)) => first.contains(c),
        // In one of the ranges that it has
        (1, Some(c)) => first
            .as_chunks()
            .0
            .iter()
            .any(|[from, to]| (from..=to).contains(&c)),
        (0 | 1, None) => false,
        // The same in both
        (2, c) => first.get(*at) == c,
        // The start of the whole first text, or of what fits of it
        _ => {
            let rest = second.get(*at..).unwrap_or_default();
            first
                .iter()
                .take(count - at)
                .enumerate()
                .all(|(n, c)| rest.get(n) == Some(c))
        }
    };
    let bits = |all: usize| (1u32 << all) - 1;
    let hits = (0..count).filter(hit).fold(0, |hits, at| hits | 1 << at);
    Found {
        hits: match mode >> 4 & 3 {
            1 => hits ^ bits(count),
            3 => hits ^ bits(second.len()),
            _ => hits,
        },
        ends: [first.len() < count, second.len() < count],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_bits_come_out_as_the_manual_says() {
        let run = |mnemonic, a, b| on_bits(mnemonic, [a, b], 32);
        assert_eq!(run(Mnemonic::Blsi, 0b1100, 0), (0b0100, Some(true)));
        assert_eq!(run(Mnemonic::Blsi, 0, 0), (0, Some(false)));
        assert_eq!(run(Mnemonic::Bzhi, 0xFFFF, 4), (0xF, Some(false)));
        assert_eq!(run(Mnemonic::Bzhi, 0xFFFF, 0x100), (0, Some(false)));
        assert_eq!(run(Mnemonic::Bzhi, 0xFFFF, 31), (0xFFFF, Some(false)));
        assert_eq!(run(Mnemonic::Bzhi, 0xFFFF, 32), (0xFFFF, Some(true)));
        assert_eq!(run(Mnemonic::Bzhi, 0xFFFF, 0xFF), (0xFFFF, Some(true)));
        assert_eq!(
            run(Mnemonic::Bextr, 0x1234_5678, 0x0C04),
            (0x567, Some(false))
        );
        assert_eq!(
            run(Mnemonic::Bextr, 0x8000_0000, 0x2000),
            (0x8000_0000, Some(false))
        );
        assert_eq!(run(Mnemonic::Bextr, 0x8000_0000, 0xFF40), (0, Some(false)));
        assert_eq!(run(Mnemonic::Bextr, 0x8000_0000, 0xFFFF), (0, Some(false)));
        assert_eq!(run(Mnemonic::Pdep, 0b1011, 0xF0F0), (0xB0, None));
        assert_eq!(
            run(Mnemonic::Pdep, 0xFFFF_FFFF, 0x8000_0001),
            (0x8000_0001, None)
        );
        assert_eq!(run(Mnemonic::Rorx, 0x1234_5678, 36), (0x8123_4567, None));
        let wide = |mnemonic, a, b| on_bits(mnemonic, [a, b], 64);
        assert_eq!(
            wide(Mnemonic::Bzhi, u64::MAX, 63),
            (u64::MAX >> 1, Some(false))
        );
        assert_eq!(wide(Mnemonic::Bzhi, u64::MAX, 64), (u64::MAX, Some(true)));
        assert_eq!(
            wide(Mnemonic::Rorx, 0x12, 68),
            (0x2000_0000_0000_0001, None)
        );
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "ssse3")]
    fn pairs_here(raw: [u8; 16]) -> [(Mnemonic, [u8; 16]); 6] {
        use std::arch::x86_64::*;
        let halves = [&raw[..8], &raw[8..]].map(|h| i64::from_le_bytes(h.try_into().unwrap()));
        let x = _mm_set_epi64x(halves[1], halves[0]);
        [
            (Mnemonic::Phaddw, _mm_hadd_epi16(x, x)),
            (Mnemonic::Phaddd, _mm_hadd_epi32(x, x)),
            (Mnemonic::Phaddsw, _mm_hadds_epi16(x, x)),
            (Mnemonic::Phsubw, _mm_hsub_epi16(x, x)),
            (Mnemonic::Phsubd, _mm_hsub_epi32(x, x)),
            (Mnemonic::Phsubsw, _mm_hsubs_epi16(x, x)),
        ]
        .map(|(mnemonic, value)| {
            let halves = [
                _mm_cvtsi128_si64(value),
                _mm_cvtsi128_si64(_mm_unpackhi_epi64(value, value)),
            ];
            let mut raw = [0; 16];
            raw[..8].copy_from_slice(&halves[0].to_le_bytes());
            raw[8..].copy_from_slice(&halves[1].to_le_bytes());
            (mnemonic, raw)
        })
    }

    #[cfg(target_arch = "x86_64")]
    #[allow(unsafe_code)]
    #[test]
    fn pairs_come_out_as_in_the_processor() {
        if !is_x86_feature_detected!("ssse3") {
            return;
        }
        let edges = [0, 1, 0x7F, 0x80, 0xFF];
        let mut seed = 1usize;
        for _ in 0..2000 {
            let raw = std::array::from_fn(|_| {
                seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                edges[(seed >> 33) % edges.len()]
            });
            // SAFETY: the processor has the instructions
            for (mnemonic, seen) in unsafe { pairs_here(raw) } {
                assert_eq!(
                    on_pairs(mnemonic, &raw).repeat(2),
                    seen,
                    "{mnemonic:?} {raw:x?}"
                );
            }
        }
    }

    /// The comparisons that the processor of this machine makes, for each mode that the macro gets.
    #[cfg(target_arch = "x86_64")]
    macro_rules! same_as_here {
        ($texts:expr, $($mode:literal)*) => {$(
            for (first, second, lengths) in $texts {
                // SAFETY: the test only gets here on a processor with SSE4.2
                unsafe { same::<$mode>(first, second, *lengths) };
            }
        )*};
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "sse4.2")]
    fn same<const MODE: i32>(first: &[u8; 16], second: &[u8; 16], [a, b]: [i32; 2]) {
        use std::arch::x86_64::*;
        let load = |raw: &[u8; 16]| {
            let [low, high] = [&raw[..8], &raw[8..]]
                .map(|half| i64::from_le_bytes(half.try_into().expect("eight bytes")));
            _mm_set_epi64x(high, low)
        };
        let bytes = |value| {
            let halves = [_mm_extract_epi64::<0>(value), _mm_extract_epi64::<1>(value)];
            halves.map(i64::to_le_bytes).concat()
        };
        let (x, y) = (load(first), load(second));
        let lengths = [a, b].map(|n| u64::from(n.unsigned_abs()));
        for (lengths, index, mask, flags) in [
            (
                None,
                _mm_cmpistri::<MODE>(x, y),
                _mm_cmpistrm::<MODE>(x, y),
                [
                    _mm_cmpistrc::<MODE>(x, y),
                    _mm_cmpistrz::<MODE>(x, y),
                    _mm_cmpistrs::<MODE>(x, y),
                    _mm_cmpistro::<MODE>(x, y),
                ],
            ),
            (
                Some(lengths),
                _mm_cmpestri::<MODE>(x, a, y, b),
                _mm_cmpestrm::<MODE>(x, a, y, b),
                [
                    _mm_cmpestrc::<MODE>(x, a, y, b),
                    _mm_cmpestrz::<MODE>(x, a, y, b),
                    _mm_cmpestrs::<MODE>(x, a, y, b),
                    _mm_cmpestro::<MODE>(x, a, y, b),
                ],
            ),
        ] {
            let found = compare(first, second, lengths, MODE as u8);
            let what = format!("{MODE:#x} {first:x?} {second:x?} {lengths:?}");
            assert_eq!(found.index(MODE as u8), index as u64, "{what}");
            assert_eq!(found.mask(MODE as u8)[..], bytes(mask), "{what}");
            let seen = [
                found.hits != 0,
                found.ends[1],
                found.ends[0],
                found.hits & 1 == 1,
            ];
            assert_eq!(seen.map(i32::from), flags, "{what}");
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[allow(unsafe_code)]
    #[test]
    fn texts_compare_as_the_processor_does() {
        if !is_x86_feature_detected!("sse4.2") {
            return;
        }
        // Few different characters, with some of the largest ones, so all the kinds of comparison find something
        let mut seed = 1u64;
        let mut random = |below: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) % below
        };
        let mut texts = Vec::new();
        for _ in 0..300 {
            let (kinds, zeros) = (1 + random(4), random(6));
            let mut text = |limit: u64| {
                std::array::from_fn(|_| match random(24) {
                    n if n < zeros => 0,
                    23 => 0xFE,
                    _ => 1 + random(limit) as u8,
                })
            };
            let (first, second): ([u8; 16], [u8; 16]) = (text(kinds), text(kinds + 1));
            let lengths = [0, 0].map(|_| match random(8) {
                0 => i32::MIN,
                1 => -(random(20) as i32),
                _ => random(20) as i32,
            });
            texts.push((first, second, lengths));
        }
        same_as_here!(&texts,
            0x00 0x01 0x02 0x03 0x04 0x05 0x06 0x07 0x08 0x09 0x0A 0x0B 0x0C 0x0D 0x0E 0x0F
            0x10 0x11 0x12 0x13 0x14 0x15 0x16 0x17 0x18 0x19 0x1A 0x1B 0x1C 0x1D 0x1E 0x1F
            0x20 0x25 0x2A 0x2F
            0x30 0x31 0x32 0x33 0x34 0x35 0x36 0x37 0x38 0x39 0x3A 0x3B 0x3C 0x3D 0x3E 0x3F
            0x40 0x41 0x46 0x47 0x48 0x4D 0x52 0x5C 0x63 0x6E 0x70 0x75 0x7B 0x7C 0x7D 0x7F);
    }
}
