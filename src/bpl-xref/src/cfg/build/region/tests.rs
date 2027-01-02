//! What the search takes from each instruction, against what the processor
//! does with the same bytes. The text of a form is the one of a disassembler.

use iced_x86::ConditionCode;

use super::paths::tests::{CONDITIONS, Eflags, negative};
use super::*;
use crate::x86::decode_bytes;

const EAX: usize = 0;
const ECX: usize = 2;
const EDX: usize = 3;
const ESP: usize = 6;

/// The processor, with a memory that holds `loaded` everywhere.
#[derive(Clone, Debug)]
struct Cpu {
    /// In the order of `GPR`.
    registers: [u64; 8],
    flags: Eflags,
    loaded: u64,
    /// Whether an instruction wrote a flag that a condition reads.
    raised: bool,
}

fn ones(bits: u32) -> u64 {
    (1 << bits) - 1
}

impl Cpu {
    fn part(&self, register: usize, bits: u32) -> u64 {
        self.registers[register] & ones(bits)
    }

    /// Writes the low `bits` bits and leaves the others.
    fn put(&mut self, register: usize, bits: u32, value: u64) {
        let above = self.registers[register] & !ones(bits);
        self.registers[register] = above | value & ones(bits);
    }

    fn raise(&mut self, flags: Eflags) {
        self.flags = flags;
        self.raised = true;
    }

    fn compare(&mut self, register: usize, bits: u32, with: u64) {
        let value = self.part(register, bits);
        self.raise(Eflags::of_difference(value, with, bits));
    }

    fn subtract(&mut self, register: usize, bits: u32, by: u64) {
        self.compare(register, bits, by);
        let value = self.part(register, bits).wrapping_sub(by);
        self.put(register, bits, value);
    }

    fn add(&mut self, register: usize, bits: u32, by: u64) {
        let value = self.part(register, bits);
        self.raise(Eflags::of_sum(value, by, bits));
        self.put(register, bits, value + by);
    }

    /// The result of `and`, `or`, `xor` or `test`.
    fn logic(&mut self, register: usize, bits: u32, value: u64, written: bool) {
        self.raise(Eflags::of(value, bits, false, false));
        if written {
            self.put(register, bits, value);
        }
    }

    fn and(&mut self, register: usize, bits: u32, mask: u64) {
        self.logic(register, bits, self.part(register, bits) & mask, true);
    }

    /// `inc` and `dec` leave the carry as it was.
    fn step(&mut self, register: usize, by: u64) {
        let carry = self.flags.carry;
        self.add(register, 32, by);
        self.flags.carry = carry;
    }

    fn shift_right(&mut self, register: usize, by: u32) {
        let value = self.registers[register];
        let carry = value >> (by - 1) & 1 == 1;
        // Only for one place is the overflow defined.
        let overflow = by == 1 && negative(value, 32);
        self.raise(Eflags::of(value >> by, 32, carry, overflow));
        self.registers[register] = value >> by;
    }
}

/// What of `ecx` the search knows after an instruction, from any value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Known {
    All,
    Low(u8),
    Nothing,
}
use Known::{All, Low, Nothing};

type Form = (&'static str, &'static [u8], Known, fn(&mut Cpu));

const FORMS: &[Form] = &[
    ("cmp ecx,0x5", &[0x83, 0xf9, 0x05], All, |cpu| {
        cpu.compare(ECX, 32, 5)
    }),
    ("cmp ecx,0xfffffffd", &[0x83, 0xf9, 0xfd], All, |cpu| {
        cpu.compare(ECX, 32, 0xffff_fffd)
    }),
    (
        "cmp ecx,0x12345678",
        &[0x81, 0xf9, 0x78, 0x56, 0x34, 0x12],
        All,
        |cpu| cpu.compare(ECX, 32, 0x1234_5678),
    ),
    ("cmp cl,0x5", &[0x80, 0xf9, 0x05], All, |cpu| {
        cpu.compare(ECX, 8, 5)
    }),
    ("cmp cl,0xfd", &[0x80, 0xf9, 0xfd], All, |cpu| {
        cpu.compare(ECX, 8, 0xfd)
    }),
    ("cmp cx,0xfffd", &[0x66, 0x83, 0xf9, 0xfd], All, |cpu| {
        cpu.compare(ECX, 16, 0xfffd)
    }),
    (
        "cmp eax,0x1234",
        &[0x3d, 0x34, 0x12, 0x00, 0x00],
        All,
        |cpu| cpu.compare(EAX, 32, 0x1234),
    ),
    ("cmp al,0x5", &[0x3c, 0x05], All, |cpu| {
        cpu.compare(EAX, 8, 5)
    }),
    ("cmp ecx,eax", &[0x39, 0xc1], All, |cpu| {
        cpu.compare(ECX, 32, cpu.part(EAX, 32))
    }),
    ("cmp ch,0x5", &[0x80, 0xfd, 0x05], All, |cpu| {
        cpu.raise(Eflags::of_difference(cpu.part(ECX, 16) >> 8, 5, 8));
    }),
    ("test ecx,ecx", &[0x85, 0xc9], All, |cpu| {
        cpu.logic(ECX, 32, cpu.part(ECX, 32), false)
    }),
    ("test cl,cl", &[0x84, 0xc9], All, |cpu| {
        cpu.logic(ECX, 8, cpu.part(ECX, 8), false)
    }),
    ("test cx,cx", &[0x66, 0x85, 0xc9], All, |cpu| {
        cpu.logic(ECX, 16, cpu.part(ECX, 16), false)
    }),
    ("test ecx,eax", &[0x85, 0xc1], All, |cpu| {
        cpu.logic(ECX, 32, cpu.part(ECX, 32) & cpu.part(EAX, 32), false)
    }),
    ("test cl,ch", &[0x84, 0xe9], All, |cpu| {
        let high = cpu.part(ECX, 16) >> 8;
        cpu.logic(ECX, 8, cpu.part(ECX, 8) & high, false);
    }),
    ("or ecx,ecx", &[0x09, 0xc9], All, |cpu| {
        cpu.logic(ECX, 32, cpu.part(ECX, 32), true)
    }),
    ("and ecx,ecx", &[0x21, 0xc9], All, |cpu| {
        cpu.logic(ECX, 32, cpu.part(ECX, 32), true)
    }),
    ("xor ecx,ecx", &[0x31, 0xc9], All, |cpu| {
        cpu.logic(ECX, 32, 0, true)
    }),
    ("sub ecx,ecx", &[0x29, 0xc9], All, |cpu| {
        cpu.subtract(ECX, 32, cpu.part(ECX, 32))
    }),
    ("xor cl,cl", &[0x30, 0xc9], Nothing, |cpu| {
        cpu.logic(ECX, 8, 0, true)
    }),
    // Of two registers, only the same one twice is a function of one.
    ("or ecx,eax", &[0x09, 0xc1], Nothing, |cpu| {
        cpu.logic(ECX, 32, cpu.part(ECX, 32) | cpu.part(EAX, 32), true)
    }),
    ("and ecx,eax", &[0x21, 0xc1], Nothing, |cpu| {
        cpu.and(ECX, 32, cpu.part(EAX, 32))
    }),
    ("xor ecx,eax", &[0x31, 0xc1], Nothing, |cpu| {
        cpu.logic(ECX, 32, cpu.part(ECX, 32) ^ cpu.part(EAX, 32), true)
    }),
    ("sub ecx,eax", &[0x29, 0xc1], Nothing, |cpu| {
        cpu.subtract(ECX, 32, cpu.part(EAX, 32))
    }),
    ("sub cl,ch", &[0x28, 0xe9], Nothing, |cpu| {
        cpu.subtract(ECX, 8, cpu.part(ECX, 16) >> 8)
    }),
    ("and ecx,0x7", &[0x83, 0xe1, 0x07], All, |cpu| {
        cpu.and(ECX, 32, 7)
    }),
    (
        "and ecx,0xff",
        &[0x81, 0xe1, 0xff, 0x00, 0x00, 0x00],
        All,
        |cpu| cpu.and(ECX, 32, 0xff),
    ),
    ("and ecx,0x0", &[0x83, 0xe1, 0x00], All, |cpu| {
        cpu.and(ECX, 32, 0)
    }),
    ("and ecx,0x6", &[0x83, 0xe1, 0x06], Nothing, |cpu| {
        cpu.and(ECX, 32, 6)
    }),
    ("and ecx,0xfffffff8", &[0x83, 0xe1, 0xf8], Nothing, |cpu| {
        cpu.and(ECX, 32, 0xffff_fff8)
    }),
    ("and cl,0x7", &[0x80, 0xe1, 0x07], Low(8), |cpu| {
        cpu.and(ECX, 8, 7)
    }),
    ("and cx,0x7", &[0x66, 0x83, 0xe1, 0x07], Low(16), |cpu| {
        cpu.and(ECX, 16, 7)
    }),
    ("sub ecx,0x8", &[0x83, 0xe9, 0x08], All, |cpu| {
        cpu.subtract(ECX, 32, 8)
    }),
    ("sub ecx,0xfffffff8", &[0x83, 0xe9, 0xf8], All, |cpu| {
        cpu.subtract(ECX, 32, 0xffff_fff8)
    }),
    ("sub cl,0x8", &[0x80, 0xe9, 0x08], Nothing, |cpu| {
        cpu.subtract(ECX, 8, 8)
    }),
    ("add ecx,0x8", &[0x83, 0xc1, 0x08], All, |cpu| {
        cpu.add(ECX, 32, 8)
    }),
    ("add ecx,0xfffffffc", &[0x83, 0xc1, 0xfc], All, |cpu| {
        cpu.add(ECX, 32, 0xffff_fffc)
    }),
    ("add cl,0x8", &[0x80, 0xc1, 0x08], Nothing, |cpu| {
        cpu.add(ECX, 8, 8)
    }),
    ("inc ecx", &[0x41], All, |cpu| cpu.step(ECX, 1)),
    ("dec ecx", &[0x49], All, |cpu| cpu.step(ECX, 0xffff_ffff)),
    ("inc cl", &[0xfe, 0xc1], Nothing, |cpu| {
        let carry = cpu.flags.carry;
        cpu.add(ECX, 8, 1);
        cpu.flags.carry = carry;
    }),
    ("shr ecx,1", &[0xd1, 0xe9], All, |cpu| {
        cpu.shift_right(ECX, 1)
    }),
    ("shr ecx,0x14", &[0xc1, 0xe9, 0x14], All, |cpu| {
        cpu.shift_right(ECX, 20)
    }),
    ("shr ecx,0x0", &[0xc1, 0xe9, 0x00], All, |_| {}),
    // The processor takes the count modulo 32.
    ("shr ecx,0x21", &[0xc1, 0xe9, 0x21], All, |cpu| {
        cpu.shift_right(ECX, 1)
    }),
    ("shr cl,0x2", &[0xc0, 0xe9, 0x02], Nothing, |cpu| {
        let value = cpu.part(ECX, 8);
        cpu.raise(Eflags::of(value >> 2, 8, value >> 1 & 1 == 1, false));
        cpu.put(ECX, 8, value >> 2);
    }),
    ("shr ecx,cl", &[0xd3, 0xe9], Nothing, |cpu| {
        let count = cpu.part(ECX, 5) as u32;
        if count != 0 {
            cpu.shift_right(ECX, count);
        }
    }),
    ("mov ecx,0x3", &[0xb9, 0x03, 0x00, 0x00, 0x00], All, |cpu| {
        cpu.registers[ECX] = 3
    }),
    ("mov ecx,eax", &[0x89, 0xc1], All, |cpu| {
        cpu.registers[ECX] = cpu.registers[EAX]
    }),
    ("mov eax,ecx", &[0x89, 0xc8], All, |cpu| {
        cpu.registers[EAX] = cpu.registers[ECX]
    }),
    ("mov ecx,DWORD PTR [eax]", &[0x8b, 0x08], Nothing, |cpu| {
        cpu.registers[ECX] = cpu.loaded
    }),
    (
        "mov cx,WORD PTR [eax]",
        &[0x66, 0x8b, 0x08],
        Nothing,
        |cpu| cpu.put(ECX, 16, cpu.loaded),
    ),
    ("mov cl,BYTE PTR [eax]", &[0x8a, 0x08], Nothing, |cpu| {
        cpu.put(ECX, 8, cpu.loaded)
    }),
    ("mov ch,BYTE PTR [eax]", &[0x8a, 0x28], Nothing, |cpu| {
        cpu.registers[ECX] = cpu.registers[ECX] & !0xff00 | (cpu.loaded & 0xff) << 8;
    }),
    ("mov cl,0x3", &[0xb1, 0x03], Nothing, |cpu| {
        cpu.put(ECX, 8, 3)
    }),
    ("mov cl,al", &[0x88, 0xc1], Nothing, |cpu| {
        cpu.put(ECX, 8, cpu.registers[EAX])
    }),
    ("mov ch,cl", &[0x88, 0xcd], Nothing, |cpu| {
        let value = cpu.registers[ECX];
        cpu.registers[ECX] = value & !0xff00 | (value & 0xff) << 8;
    }),
    ("movzx ecx,cl", &[0x0f, 0xb6, 0xc9], All, |cpu| {
        cpu.registers[ECX] = cpu.part(ECX, 8)
    }),
    ("movzx ecx,cx", &[0x0f, 0xb7, 0xc9], All, |cpu| {
        cpu.registers[ECX] = cpu.part(ECX, 16)
    }),
    ("movzx ecx,al", &[0x0f, 0xb6, 0xc8], All, |cpu| {
        cpu.registers[ECX] = cpu.part(EAX, 8)
    }),
    ("movzx ecx,ch", &[0x0f, 0xb6, 0xcd], Nothing, |cpu| {
        cpu.registers[ECX] = cpu.part(ECX, 16) >> 8
    }),
    (
        "movzx ecx,BYTE PTR [eax]",
        &[0x0f, 0xb6, 0x08],
        Nothing,
        |cpu| cpu.registers[ECX] = cpu.loaded & 0xff,
    ),
    (
        "movzx ecx,WORD PTR [eax]",
        &[0x0f, 0xb7, 0x08],
        Nothing,
        |cpu| cpu.registers[ECX] = cpu.loaded & 0xffff,
    ),
    ("movsx ecx,cl", &[0x0f, 0xbe, 0xc9], Nothing, |cpu| {
        cpu.registers[ECX] = cpu.registers[ECX] as u8 as i8 as u32 as u64;
    }),
    ("lea ecx,[eax-0x4]", &[0x8d, 0x48, 0xfc], All, |cpu| {
        cpu.registers[ECX] = cpu.registers[EAX].wrapping_sub(4) & ones(32);
    }),
    ("lea ecx,[ecx+0x10]", &[0x8d, 0x49, 0x10], All, |cpu| {
        cpu.registers[ECX] = (cpu.registers[ECX] + 0x10) & ones(32);
    }),
    ("lea ecx,[eax+ecx*4]", &[0x8d, 0x0c, 0x88], Nothing, |cpu| {
        cpu.registers[ECX] = (cpu.registers[EAX] + 4 * cpu.registers[ECX]) & ones(32);
    }),
    ("mov ecx,esp", &[0x89, 0xe1], Nothing, |cpu| {
        cpu.registers[ECX] = cpu.registers[ESP]
    }),
    (
        "lea ecx,[esp+0x8]",
        &[0x8d, 0x4c, 0x24, 0x08],
        Nothing,
        |cpu| {
            cpu.registers[ECX] = (cpu.registers[ESP] + 8) & ones(32);
        },
    ),
    ("xchg edx,ecx", &[0x87, 0xca], Nothing, |cpu| {
        cpu.registers.swap(ECX, EDX)
    }),
    ("neg ecx", &[0xf7, 0xd9], Nothing, |cpu| {
        let value = cpu.registers[ECX];
        cpu.raise(Eflags::of_difference(0, value, 32));
        cpu.registers[ECX] = 0u64.wrapping_sub(value) & ones(32);
    }),
    ("shl ecx,0x2", &[0xc1, 0xe1, 0x02], Nothing, |cpu| {
        let value = cpu.registers[ECX] << 2;
        cpu.raise(Eflags::of(
            value & ones(32),
            32,
            value >> 32 & 1 == 1,
            false,
        ));
        cpu.registers[ECX] = value & ones(32);
    }),
    ("or ecx,0x1", &[0x83, 0xc9, 0x01], Nothing, |cpu| {
        cpu.logic(ECX, 32, cpu.part(ECX, 32) | 1, true);
    }),
    (
        "test ecx,0x1",
        &[0xf7, 0xc1, 0x01, 0x00, 0x00, 0x00],
        All,
        |cpu| {
            cpu.logic(ECX, 32, cpu.part(ECX, 32) & 1, false);
        },
    ),
    ("nop", &[0x90], All, |_| {}),
];

/// Values on the edges of the forms and of the three widths.
const EDGES: [u64; 20] = [
    0,
    1,
    3,
    5,
    7,
    8,
    9,
    0x7f,
    0x80,
    0xfd,
    0x100,
    0x7fff,
    0x8000,
    0xffff,
    0x1_0000,
    0x1234_5678,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_fff8,
    0xffff_ffff,
];

/// The state that `forms` leave, from any registers.
fn after(forms: &[&Form]) -> State {
    let mut state = State::new(WIDTH);
    for (text, bytes, ..) in forms {
        let instruction = decode_bytes(bytes, Va(0x40_1000)).unwrap();
        assert_eq!(usize::from(instruction.len), bytes.len(), "{text}");
        Effect::of(&instruction).apply(&mut state);
    }
    state
}

/// Compares the registers and the branches of the state with the processor,
/// from every pair of edges. Returns how many facts were compared.
fn agree(forms: &[&Form]) -> u64 {
    let names = || forms.iter().map(|form| form.0).collect::<Vec<_>>();
    let state = after(forms);
    let branches = CONDITIONS.map(|condition| (condition, state.when(condition)));
    let mut compared = 0;
    for (at, &ecx) in EDGES.iter().enumerate() {
        let eax = EDGES[(at * 7 + 3) % EDGES.len()];
        let start = [eax, 0x33, ecx, 0x0102_0304, 0x55, 0x66, 0x77, 0x88];
        let loaded = EDGES[(at * 11 + 6) % EDGES.len()];
        let mut cpu = Cpu {
            registers: start,
            flags: Eflags::default(),
            loaded,
            raised: false,
        };
        for (.., run) in forms {
            run(&mut cpu);
        }
        for register in 0..8 {
            if let Some((value, bits)) = state.reads(register, &start) {
                assert_eq!(
                    value & ones(u32::from(bits)),
                    cpu.part(usize::from(register), u32::from(bits)),
                    "{:?} from ecx {ecx:#x}, eax {eax:#x}, register {register}",
                    names()
                );
                compared += 1;
            }
        }
        for (condition, states) in &branches {
            match states {
                When::States(states) => {
                    assert_eq!(
                        states.iter().any(|state| state.admits(&start)),
                        cpu.flags.takes(*condition),
                        "{:?} {condition:?} from ecx {ecx:#x}, eax {eax:#x}",
                        names()
                    );
                    compared += 1;
                }
                When::Above => assert!(!cpu.raised, "{:?} {condition:?}", names()),
                When::Unknown | When::Full => {}
            }
        }
    }
    compared
}

#[test]
fn each_form_leaves_what_the_processor_leaves() {
    for form in FORMS {
        agree(&[form]);
        let known = match after(&[form]).reads(ECX as u8, &[0; 8]) {
            Some((_, 32)) => All,
            Some((_, bits)) => Low(bits),
            None => Nothing,
        };
        assert_eq!(known, form.2, "{}", form.0);
    }
}

#[test]
fn two_and_three_forms_in_a_row_leave_what_the_processor_leaves() {
    let mut compared = 0;
    for first in FORMS {
        for second in FORMS {
            compared += agree(&[first, second]);
        }
    }
    // Every pair again, with a third form that changes with it.
    for (at, first) in FORMS.iter().enumerate() {
        for (to, second) in FORMS.iter().enumerate() {
            let third = &FORMS[(5 * at + 11 * to) % FORMS.len()];
            compared += agree(&[first, second, third]);
        }
    }
    assert!(compared > 1_000_000, "{compared}");
}

#[test]
fn an_instruction_that_is_not_followed_leaves_nothing_known() {
    let effect = |bytes: &[u8]| Effect::of(&decode_bytes(bytes, Va(0x40_1000)).unwrap());
    let known = |state: &State| {
        let flags = CONDITIONS.map(|condition| !matches!(state.when(condition), When::Unknown));
        (state.reads(ECX as u8, &[0; 8]).is_some(), flags)
    };
    // sub cl, 8 / sub cx, 8 / pushad, whose access is incomplete
    let forms: [&[u8]; 3] = [&[0x80, 0xe9, 0x08], &[0x66, 0x83, 0xe9, 0x08], &[0x60]];
    for form in forms {
        // cmp ecx, 5
        let mut state = State::new(WIDTH);
        effect(&[0x83, 0xf9, 0x05]).apply(&mut state);
        assert_eq!(known(&state), (true, [true; 12]));
        effect(form).apply(&mut state);
        assert_eq!(known(&state), (false, [false; 12]), "{form:x?}");
    }
    // vzeroall writes no general register and no flag, but has more registers
    // than its access holds.
    let zeroes = effect(&[0xc5, 0xfc, 0x77]);
    assert!(!zeroes.listed && !zeroes.keeps_all());
}

#[test]
fn the_flags_of_a_result_decide_every_branch_only_when_they_come_from_it() {
    let decided = |bytes: &[u8]| {
        let mut state = State::new(WIDTH);
        let instruction = decode_bytes(bytes, Va(0x40_1000)).unwrap();
        Effect::of(&instruction).apply(&mut state);
        CONDITIONS.map(|condition| matches!(state.when(condition), When::States(_)))
    };
    // and ecx, 7 / or ecx, ecx / xor ecx, ecx leave no carry and no overflow.
    let logic: [&[u8]; 3] = [&[0x83, 0xe1, 0x07], &[0x09, 0xc9], &[0x31, 0xc9]];
    for form in logic {
        assert_eq!(decided(form), [true; 12], "{form:x?}");
    }
    // add ecx, 5 / inc ecx / shr ecx, 2
    let others: [&[u8]; 3] = [&[0x83, 0xc1, 0x05], &[0x41], &[0xc1, 0xe9, 0x02]];
    let zero_or_sign = CONDITIONS.map(|condition| {
        use Condition::{Equal, Negative, NotEqual, NotNegative};
        matches!(condition, Equal | NotEqual | Negative | NotNegative)
    });
    for form in others {
        assert_eq!(decided(form), zero_or_sign, "{form:x?}");
    }
}

#[test]
fn the_sixteen_branches_go_where_the_flags_send_them() {
    // `jcc` by its number, from the flags of the manual.
    let taken = |number: u8, flags: Eflags| {
        let holds = match number >> 1 {
            1 => flags.carry,
            2 => flags.zero,
            3 => flags.carry || flags.zero,
            4 => flags.sign,
            6 => flags.sign != flags.overflow,
            7 => flags.zero || flags.sign != flags.overflow,
            _ => unreachable!(),
        };
        holds == (number & 1 == 0)
    };
    let shapes: [(&[u8], u32); 3] = [
        (&[0x81, 0xf9], 32),
        (&[0x66, 0x81, 0xf9], 16),
        (&[0x80, 0xf9], 8),
    ];
    for (opcode, bits) in shapes {
        let size = 1u64 << bits;
        let edges = [0, 1, size / 2 - 1, size / 2, size / 2 + 1, size - 1];
        for with in edges {
            let mut bytes = opcode.to_vec();
            bytes.extend_from_slice(&with.to_le_bytes()[..bits as usize / 8]);
            let compare = decode_bytes(&bytes, Va(0x40_1000)).unwrap();
            let mut state = State::new(WIDTH);
            Effect::of(&compare).apply(&mut state);
            for number in 0..16u8 {
                let branch = decode_bytes(&[0x70 | number, 0x00], Va(0x40_1010)).unwrap();
                let Some(condition) = condition(branch.condition) else {
                    assert!(matches!(number, 0x0 | 0x1 | 0xa | 0xb), "{number:x}");
                    continue;
                };
                let When::States(states) = state.when(condition) else {
                    panic!("{number:x} after {bytes:x?}");
                };
                for value in edges {
                    // The bits above the part are not compared.
                    let ecx = value | 0x5a5a_5a5a & !ones(bits) & ones(32);
                    let start = [0, 0, ecx, 0, 0, 0, 0, 0];
                    assert_eq!(
                        states.iter().any(|state| state.admits(&start)),
                        taken(number, Eflags::of_difference(value, with, bits)),
                        "{number:x} of {value:#x} after {bytes:x?}"
                    );
                }
            }
        }
    }
    assert_eq!(condition(ConditionCode::None), None);
}

#[test]
fn the_ways_out_of_a_state_pay_for_its_facts() {
    let mut state = State::new(WIDTH);
    let mut work = Vec::new();
    for field in 0..=paths::MAX_FACTS {
        assert_eq!(state.facts(), field);
        work.push([1, 2, 100].map(|ways| ways_work(&state, ways)));
        if field < paths::MAX_FACTS {
            state.and(0, (1 << (31 - field)) - 1, 32);
            state.compare(0, 1, 32, false);
            let When::States(states) = state.when(paths::Condition::NotEqual) else {
                panic!("{field}");
            };
            state = states[0];
        }
    }
    // One state more than the ways, with the fact of the way.
    assert_eq!(work[0], [48, 72, 2_424]);
    assert_eq!(work[1], [96, 144, 4_848]);
    assert_eq!(work[7], [384, 576, 19_392]);
    // The way out of a full state has no room for another fact.
    assert_eq!(work[8], work[7]);
}
