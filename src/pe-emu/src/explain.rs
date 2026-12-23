//! Text of a fault, with what failed and where the bad pointer came from, enough to fill in the missing field.

use iced_x86::{
    Decoder, DecoderOptions, Formatter, Instruction, InstructionInfoFactory, IntelFormatter,
    Mnemonic, OpAccess, OpKind, Register,
};
use unicorn_engine::uc_error;

use crate::Error;
use crate::emu::{Emu, import_name};
use crate::image::Import;
use crate::pages::code_at;
use crate::run::{Access, Budget, Call, Cpu, Trouble};

/// Distance from a function start that is still decoded from there.
const FAR: u64 = 0x4000;
/// Bytes to try before the instruction when no function start is known.
const NEAR: u64 = 48;
const SHOWN: usize = 5;

fn interrupt_name(number: u32) -> &'static str {
    match number {
        0 => "division error",
        1 => "debug trap",
        3 => "breakpoint",
        4 => "overflow",
        5 => "bound error",
        12 => "stack fault",
        13 => "general protection fault",
        14 => "page fault",
        16 => "x87 error",
        17 => "misaligned access",
        19 => "SSE error",
        0x29 => "fast fail",
        0x2C => "failed assertion",
        0x2D => "debugger call",
        0x2E => "system call",
        _ => "exception",
    }
}

/// Whether an instruction changes a register, in any of its sizes.
fn writes(info: &mut InstructionInfoFactory, i: &Instruction, register: Register) -> bool {
    let changes = |a: OpAccess| {
        matches!(
            a,
            OpAccess::Write | OpAccess::CondWrite | OpAccess::ReadWrite | OpAccess::ReadCondWrite
        )
    };
    let used = info.info(i).used_registers();
    used.iter()
        .any(|r| r.register().full_register() == register.full_register() && changes(r.access()))
}

impl Emu {
    pub(crate) fn explain(
        &self,
        call: &Call,
        budget: &Budget,
        stop: Option<Trouble>,
        error: Option<uc_error>,
    ) -> Error {
        let running = format!("running {}", self.place_name(call.addr));
        let mut import = None;
        let ran = || budget.instructions - self.instructions_left();
        let (what, pc) = match stop {
            Some(Trouble::Instructions) => {
                return Error::Fault(format!(
                    "no return after {} instructions, {running}, {}, raise --max-instructions",
                    ran(),
                    self.stopped_at()
                ));
            }
            Some(Trouble::Seconds) => {
                return Error::Fault(format!(
                    "no return after {} and {} instructions, {running}, {}, raise --max-seconds",
                    if budget.outer_time {
                        "the time of the outer call".into()
                    } else {
                        format!("{} s", call.seconds)
                    },
                    ran(),
                    self.stopped_at()
                ));
            }
            Some(Trouble::Access { kind, at, size }) => {
                let kind = match kind {
                    Access::Read => "read",
                    Access::Write => "write",
                    Access::Fetch => "fetch",
                };
                import = self.wanted(at, call.addr);
                let note = if let Some(import) = import {
                    format!(", the import {},", import_name(import))
                } else if self.below_stack(at) {
                    ", below the end of the stack,".into()
                } else if kind == "write" && !self.can_write(at, size as u64) {
                    ", which is read-only,".into()
                } else {
                    String::new()
                };
                (format!("{kind} of {size} bytes at {at:#x}{note}"), None)
            }
            Some(Trouble::NoFloat) => return self.no_float(call.addr),
            Some(Trouble::Wrong(at)) => ("unsupported instruction".into(), Some(at)),
            Some(Trouble::Invalid(at)) => ("invalid instruction".into(), Some(at)),
            Some(Trouble::Crowded) => {
                return Error::Fault(format!(
                    "too many instructions that the emulator can't translate in the code that ran so far, {running}, {}, open the file again",
                    self.stopped_at()
                ));
            }
            Some(Trouble::Interrupt { number, pc }) => {
                let name = interrupt_name(number);
                let code = match number {
                    0x29 => format!(
                        " with code {:#x}",
                        self.cpu(None).regs.get(1).unwrap_or(&0) & 0xFFFF_FFFF
                    ),
                    _ => String::new(),
                };
                let number = if number < 0x20 {
                    number.to_string()
                } else {
                    format!("{number:#x}")
                };
                (format!("{name}{code} (interrupt {number})"), Some(pc))
            }
            Some(Trouble::System { pc }) => ("system call".into(), Some(pc)),
            _ => match error {
                Some(uc_error::INSN_INVALID) => ("invalid instruction".into(), None),
                Some(e) => (format!("emulator error {e:?}"), None),
                None => {
                    let pc = self.cpu(None).pc;
                    return Error::Fault(format!("stopped, {running}, at {}", self.place_name(pc)));
                }
            },
        };
        let mut cpu = self.cpu(pc);
        if let Some(Trouble::Interrupt { number, .. }) = stop {
            cpu.pc = self.interrupt_start(cpu.pc, number);
        }
        let mut lines = vec![format!("{what} in {}, {running}", self.place_name(cpu.pc))];
        if let Some(Trouble::Access { kind, .. }) = stop {
            lines.extend(self.why_not_brought().map(|why| format!("  {why}")));
            if kind == Access::Fetch {
                if let Ok(back) = self.read_word(cpu.value(Register::RSP)) {
                    lines.push(format!("  return address {}", self.place_name(back)));
                }
            } else if let Some(import) = import {
                lines.push(format!(
                    "  it is data of another file, so write the address of a block with its value to {:#x}",
                    import.slot
                ));
            }
        }
        let before = self.leading_to(cpu.pc, call.addr);
        lines.extend(
            before
                .iter()
                .skip(before.len().saturating_sub(SHOWN))
                .map(|i| self.shown(i)),
        );
        if let Some((last, before)) = before.split_last() {
            for base in bases(last) {
                lines.push(format!(
                    "  {} = {}",
                    name(base),
                    self.place_name(cpu.value(base))
                ));
                if let Some(place) = self.source(before, base, &cpu) {
                    lines.push(format!("  loaded from [{}]", self.place_name(place)));
                }
            }
        }
        Error::Fault(lines.join("\n"))
    }

    /// The import whose data an access was after. That can be larger than the room of an import here, so a register
    /// with the address of one says it better than the address of the access.
    fn wanted(&self, at: u64, addr: u64) -> Option<&Import> {
        let cpu = self.cpu(None);
        let bases = self.leading_to(cpu.pc, addr).last().map(bases);
        let mut held = bases.into_iter().flatten().map(|base| cpu.value(base));
        held.find(|value| self.uc.get_data().is_import(*value))
            .map_or_else(|| self.unanswered(at), |value| self.unanswered(value))
    }

    /// Where the program was when a limit ran out. In the code of a replaced function, that is its caller.
    fn stopped_at(&self) -> String {
        let pc = self.cpu(None).pc;
        let caller = || {
            self.read_word(self.sp())
                .ok()
                .filter(|back| !self.in_harness(*back))
        };
        let at = if self.in_harness(pc) {
            caller()
        } else {
            Some(pc)
        };
        let mut text = at.map_or("in a replaced function".into(), |at| {
            format!("at {}", self.place_name(at))
        });
        if let Some(function) = self.spent_in {
            text += &format!(
                ", in the call that a handler made to {}",
                self.place_name(function)
            );
        }
        text
    }

    /// A software interrupt leaves the address after it, and the instruction is what matters.
    fn interrupt_start(&self, pc: u64, number: u32) -> u64 {
        let before = |size: u64| code_at(&self.uc, pc.wrapping_sub(size), size as usize);
        let one = [(3, 0xCC), (4, 0xCE)]
            .iter()
            .any(|(n, opcode)| *n == number && before(1) == [*opcode]);
        let two = (3..5).contains(&number) || number >= 0x20;
        if one {
            pc.wrapping_sub(1)
        } else if two && before(2) == [0xCD, number as u8] {
            pc.wrapping_sub(2)
        } else {
            pc
        }
    }

    fn shown(&self, i: &Instruction) -> String {
        let mut formatter = IntelFormatter::new();
        let options = formatter.options_mut();
        options.set_hex_prefix("0x");
        options.set_hex_suffix("");
        options.set_uppercase_hex(false);
        options.set_space_after_operand_separator(true);
        options.set_space_between_memory_add_operators(true);
        options.set_branch_leading_zeros(false);
        options.set_small_hex_numbers_in_decimal(false);
        options.set_rip_relative_addresses(false);
        let mut text = String::new();
        formatter.format(i, &mut text);
        format!("  {:#x}  {text}", i.ip())
    }

    /// Instructions that lead to an address, decoded from a function start when one is near.
    fn leading_to(&self, pc: u64, addr: u64) -> Vec<Instruction> {
        let named = self.function(pc).map(|(start, _)| start);
        for start in named.into_iter().chain([addr]) {
            if start <= pc
                && pc - start < FAR
                && let Some(chain) = self.decode(start, pc)
            {
                return chain;
            }
        }
        let tries = (0..=NEAR).filter_map(|n| self.decode(pc.checked_sub(n)?, pc));
        tries.max_by_key(Vec::len).unwrap_or_default()
    }

    /// Instructions from one address up to another, when they line up.
    fn decode(&self, start: u64, pc: u64) -> Option<Vec<Instruction>> {
        let raw = code_at(&self.uc, start, (pc - start) as usize + 15);
        let mut chain = Vec::new();
        for i in &mut Decoder::with_ip(self.bits(), &raw, start, DecoderOptions::NONE) {
            if i.is_invalid() || i.ip() > pc {
                return None;
            }
            chain.push(i);
            if i.ip() == pc {
                return Some(chain);
            }
        }
        None
    }

    /// Where the value of a register was loaded from, when the last change to it was a plain load.
    fn source(&self, before: &[Instruction], register: Register, cpu: &Cpu) -> Option<u64> {
        let mut info = InstructionInfoFactory::new();
        let index = before
            .iter()
            .rposition(|i| writes(&mut info, i, register))?;
        let (i, after) = (&before[index], &before[index + 1..]);
        let plain = i.mnemonic() == Mnemonic::Mov && i.op1_kind() == OpKind::Memory;
        if !plain || i.memory_index() != Register::None {
            return None;
        }
        let segment = match i.memory_segment() {
            Register::FS | Register::GS => self.teb(),
            _ => 0,
        };
        let base = i.memory_base();
        // The address that iced gives for a base of rip already counts from the next instruction
        let start = if matches!(base, Register::None | Register::RIP | Register::EIP) {
            0
        } else {
            // The register can hold something else by now
            let same = base.full_register() == register.full_register();
            if same || after.iter().any(|i| writes(&mut info, i, base)) {
                return None;
            }
            cpu.value(base)
        };
        let place = start
            .wrapping_add(i.memory_displacement64())
            .wrapping_add(segment);
        let place = if self.x64 { place } else { place & 0xFFFF_FFFF };
        // The code can come here by another way, or through a call that changes the register
        let mut there = [0; 8];
        let there = there.get_mut(..i.op0_register().size())?;
        self.peek(place, there).ok()?;
        cpu.value(register)
            .to_le_bytes()
            .starts_with(there)
            .then_some(place)
    }
}

/// Registers that hold the address of the memory that an instruction uses.
fn bases(i: &Instruction) -> Vec<Register> {
    let kinds = i.op_kinds();
    let bases = kinds.map(|kind| match kind {
        OpKind::Memory => i.memory_base(),
        OpKind::MemorySegSI | OpKind::MemorySegESI | OpKind::MemorySegRSI => Register::RSI,
        OpKind::MemoryESDI | OpKind::MemoryESEDI | OpKind::MemoryESRDI => Register::RDI,
        _ => Register::None,
    });
    let bases = bases.filter(|b| b.is_gpr());
    let narrow = i.code_size() != iced_x86::CodeSize::Code64;
    bases
        .map(|b| if narrow { narrowed(b) } else { b })
        .collect()
}

fn narrowed(register: Register) -> Register {
    match register {
        Register::RSI => Register::ESI,
        Register::RDI => Register::EDI,
        register => register,
    }
}

fn name(register: Register) -> String {
    format!("{register:?}").to_lowercase()
}

impl Cpu {
    fn value(&self, register: Register) -> u64 {
        let full = register.full_register();
        if !full.is_gpr() {
            return 0;
        }
        self.regs.get(full.number()).copied().unwrap_or(0)
    }
}
