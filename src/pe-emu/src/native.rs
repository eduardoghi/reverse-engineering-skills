//! The x87 functions, on the processor of this machine and with the registers of the emulated one.

#![allow(unsafe_code)]

use iced_x86::Code;
use unicorn_engine::{RegisterX86 as Reg, Unicorn, uc_error};

pub(crate) const STACK: [Reg; 8] = [
    Reg::ST0,
    Reg::ST1,
    Reg::ST2,
    Reg::ST3,
    Reg::ST4,
    Reg::ST5,
    Reg::ST6,
    Reg::ST7,
];
/// Registers of 16 bits, and the place of each one in the state.
const WORDS: [(Reg, usize); 3] = [(Reg::FPCW, 0), (Reg::FPSW, 4), (Reg::FPTAG, 8)];
const REGISTERS: usize = 28;
const REGISTER: usize = 10;
const MASKED: u8 = 0x3F;

/// The x87 registers, laid out as `fnsave` does.
type State = [u8; 108];

pub(crate) fn is_function(code: Code) -> bool {
    matches!(
        code,
        Code::F2xm1
            | Code::Fyl2x
            | Code::Fptan
            | Code::Fpatan
            | Code::Fxtract
            | Code::Fprem1
            | Code::Fprem
            | Code::Fyl2xp1
            | Code::Fsincos
            | Code::Fscale
            | Code::Fsin
            | Code::Fcos
    )
}

/// Runs a function here and gives the registers back to the emulator. `false` when it isn't one, or when this machine
/// doesn't have them.
pub(crate) fn run<D>(uc: &mut Unicorn<D>, code: Code) -> Result<bool, uc_error> {
    let mut state: State = [0; 108];
    for (reg, at) in WORDS {
        let value = uc.reg_read(reg)? as u16;
        state[at..at + 2].copy_from_slice(&value.to_le_bytes());
    }
    let (places, _) = state[REGISTERS..].as_chunks_mut::<REGISTER>();
    for (reg, place) in STACK.iter().zip(places) {
        place.copy_from_slice(&uc.reg_read_long(*reg)?);
    }
    // The emulator never raises an exception of the x87, and one here would end this process
    state[0] |= MASKED;
    if !execute(code, &mut state) {
        return Ok(false);
    }
    for (reg, at) in &WORDS[1..] {
        uc.reg_write(
            *reg,
            u16::from_le_bytes([state[*at], state[*at + 1]]).into(),
        )?;
    }
    let (places, _) = state[REGISTERS..].as_chunks::<REGISTER>();
    for (reg, value) in STACK.iter().zip(places) {
        uc.reg_write_long(*reg, value)?;
    }
    Ok(true)
}

#[cfg(target_arch = "x86_64")]
fn execute(code: Code, state: &mut State) -> bool {
    /// One block of assembly for each instruction, because its text has to be a literal.
    macro_rules! one_of {
        ($($name:ident $text:literal),* $(,)?) => {
            match code {
                $(Code::$name => {
                    let mut control = 0u16;
                    // SAFETY: the instruction only uses the x87 registers, which all come from the state and go back
                    // to it. `fnsave` leaves them empty, and the control word of this program is put back.
                    unsafe {
                        std::arch::asm!(
                            "fnstcw word ptr [{control}]",
                            "frstor [{state}]",
                            $text,
                            "fnsave [{state}]",
                            "fldcw word ptr [{control}]",
                            control = in(reg) &raw mut control,
                            state = in(reg) state.as_mut_ptr(),
                            out("st(0)") _, out("st(1)") _, out("st(2)") _, out("st(3)") _,
                            out("st(4)") _, out("st(5)") _, out("st(6)") _, out("st(7)") _,
                            options(nostack),
                        );
                    }
                    true
                })*
                _ => false,
            }
        };
    }
    one_of!(
        F2xm1 "f2xm1",
        Fyl2x "fyl2x",
        Fptan "fptan",
        Fpatan "fpatan",
        Fxtract "fxtract",
        Fprem1 "fprem1",
        Fprem "fprem",
        Fyl2xp1 "fyl2xp1",
        Fsincos "fsincos",
        Fscale "fscale",
        Fsin "fsin",
        Fcos "fcos",
    )
}

/// Only an x86 processor has these instructions.
#[cfg(not(target_arch = "x86_64"))]
fn execute(_: Code, _: &mut State) -> bool {
    false
}
