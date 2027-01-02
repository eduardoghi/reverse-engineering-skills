//! What the `NewInstance` that a class overrides gives, by its code.
//!
//! The code is read in a straight line. It has to hand the class that it received to the `NewInstance`
//! of `TObject`, to another one that is read the same way, or to `InitInstance` with the memory for the
//! object, and to return what that gives. Between those it may keep values in its own frame, call a
//! routine while the object and the addresses of the frame are only in registers that it does not
//! receive, and write in the object past its table. Whatever else it does, it is not known to give an
//! object of the class.

use super::ObjectReader;
use super::calls::PLAIN;
use super::kept::{Kept, hash};
use crate::classes::ClassId;
use crate::image::CodeClass;
use crate::images::{CellTarget, ImageVa};
use crate::methods::bytes_at;
use crate::rtti::section_work;
use crate::symbols::ImportTarget;
use crate::x86::{
    DecodeError, Decoder, FlowControl, Instruction, MemoryOperand, Mnemonic, OpAccess, OperandKind,
    Register,
};
use crate::{Budget, Result, Va};

/// End of the name of every `NewInstance`. One of a module that was not given is not read, and the
/// answer supposes what it gives.
const NAME: &[u8] = b"@NewInstance$qqrv";
const INIT_NAME: &[u8] = b"@System@TObject@InitInstance$qqrpv";
/// The start of `InitInstance`, up to the first field that differs between versions. It puts the class
/// that it receives in EAX at the start of the memory in EDX, and gives that memory back.
const INIT: [u8; 10] = [0x53, 0x56, 0x57, 0x89, 0xc3, 0x89, 0xd7, 0xab, 0x8b, 0x4b];
/// How many instructions of one are read. The longest one measured has 17.
const INSTRUCTIONS: usize = 64;
/// How many of them are read from one to the next, besides the one of `TObject`.
const DEPTH: usize = 4;
/// How many dwords of the frame are followed. The largest frame measured has 7.
const WORDS: usize = 16;
/// What following an instruction costs besides reading it.
pub(super) const STEP_WORK: u64 = WORDS as u64;

/// The `NewInstance` of the classes, each read once.
#[derive(Default)]
pub(super) struct Allocators {
    read: Kept<(Asked, bool)>,
    /// The classes with one in the files that does not.
    odd: Option<Vec<ClassId>>,
}

/// The code of one, the one of the class at the top of the line, and how many more are read from it.
type Asked = (ImageVa, Option<ImageVa>, usize);

/// What a register or a dword of the frame has.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Has {
    /// The class that the routine received.
    Class,
    /// The new object, of that class.
    Object,
    /// The address this far from the return address.
    Frame(i32),
    Other,
}

/// The registers in the order of their numbers, which [`Walk::registers`] has.
const REGISTERS: [Register; 8] = [
    Register::EAX,
    Register::ECX,
    Register::EDX,
    Register::EBX,
    Register::ESP,
    Register::EBP,
    Register::ESI,
    Register::EDI,
];
const EAX: usize = 0;
const EDX: usize = 2;
const ESP: usize = 4;

struct Walk {
    registers: [Has; 8],
    /// The dwords of the frame, from the one below the return address down.
    frame: [Has; WORDS],
}

/// Which one of [`Walk::frame`] is `at` from the return address, if it is one.
fn word(at: i32) -> Option<usize> {
    let below = at.checked_neg().filter(|below| below % 4 == 0)?;
    let word = usize::try_from(below / 4).ok()?.checked_sub(1)?;
    (word < WORDS).then_some(word)
}

impl Walk {
    fn new() -> Self {
        let mut registers = [Has::Other; 8];
        registers[EAX] = Has::Class;
        registers[ESP] = Has::Frame(0);
        Self {
            registers,
            frame: [Has::Other; WORDS],
        }
    }

    fn at(&self, place: i32) -> Has {
        word(place).map_or(Has::Other, |word| self.frame[word])
    }

    /// `None` where the frame has no dword, as over the return address.
    fn put(&mut self, place: i32, has: Has) -> Option<()> {
        self.frame[word(place)?] = has;
        Some(())
    }

    /// The value of a whole register, or an immediate one.
    fn value(&self, from: &OperandKind) -> Has {
        match from {
            OperandKind::Register(from) if from.is_gpr32() => self.registers[from.number()],
            _ => Has::Other,
        }
    }

    /// What the address of `place` starts from and how far it is, `None` when it is not told.
    fn place(&self, place: &MemoryOperand) -> Option<(Has, i32)> {
        let plain = place.index == Register::None
            && place.segment_prefix == Register::None
            && place.base.is_gpr32();
        plain.then(|| {
            (
                self.registers[place.base.number()],
                place.displacement as i32,
            )
        })
    }

    /// Follows `one`, which neither jumps nor calls. `None` when it does what no common one does.
    fn step(&mut self, one: &Instruction) -> Option<()> {
        let esp = match self.registers[ESP] {
            Has::Frame(at) => at,
            _ => return None,
        };
        let mut operands = one.operands().iter();
        let (first, second) = (operands.next(), operands.next());
        let kinds = (first.map(|one| one.kind), second.map(|one| one.kind));
        match (one.mnemonic, kinds) {
            (Mnemonic::Push, (Some(from), None)) if one.stack_pointer_increment == -4 => {
                let to = esp.checked_sub(4)?;
                let has = self.value(&from);
                self.put(to, has)?;
                self.registers[ESP] = Has::Frame(to);
            }
            (Mnemonic::Pop, (Some(OperandKind::Register(to)), None)) if to.is_gpr32() => {
                self.registers[ESP] = Has::Frame(esp.checked_add(4)?);
                // `pop esp` leaves what was there.
                self.registers[to.number()] = self.at(esp);
            }
            (
                Mnemonic::Add | Mnemonic::Sub,
                (
                    Some(OperandKind::Register(Register::ESP)),
                    Some(OperandKind::Immediate { value, .. }),
                ),
            ) => {
                let by = value as i32;
                let to = match one.mnemonic {
                    Mnemonic::Add => esp.checked_add(by),
                    _ => esp.checked_sub(by),
                };
                self.registers[ESP] = Has::Frame(to?);
            }
            (Mnemonic::Mov, (Some(OperandKind::Register(to)), Some(from))) if to.is_gpr32() => {
                self.registers[to.number()] = match from {
                    OperandKind::Memory(from) => match self.place(&from) {
                        Some((Has::Frame(base), by)) => self.at(base.checked_add(by)?),
                        _ => Has::Other,
                    },
                    from => self.value(&from),
                };
            }
            (Mnemonic::Mov, (Some(OperandKind::Memory(to)), Some(from))) => {
                match self.place(&to)? {
                    (Has::Object, 4..) => {}
                    (Has::Frame(base), by) if to.size.size() == 4 => {
                        let has = self.value(&from);
                        self.put(base.checked_add(by)?, has)?;
                    }
                    _ => return None,
                }
            }
            _ => {
                let writes = |access| {
                    matches!(
                        access,
                        OpAccess::Write
                            | OpAccess::ReadWrite
                            | OpAccess::CondWrite
                            | OpAccess::ReadCondWrite
                    )
                };
                let in_memory = one.operands().iter().any(|operand| {
                    matches!(operand.kind, OperandKind::Memory(_)) && writes(operand.access)
                }) || (one.access.implicit_memory().iter())
                    .any(|place| writes(place.access));
                let written = one.access.write_gpr;
                if !one.lists_its_changes() || in_memory {
                    return None;
                }
                // Nothing goes on without the place of ESP.
                for (has, register) in self.registers.iter_mut().zip(REGISTERS) {
                    if written.contains(register) {
                        *has = Has::Other;
                    }
                }
            }
        }
        Some(())
    }

    /// Follows a call that gives the object, or one of another routine. `None` when the first one does
    /// not receive the class, or when the other one can change the object or the frame.
    fn call(&mut self, makes: bool) -> Option<()> {
        let Has::Frame(esp) = self.registers[ESP] else {
            return None;
        };
        // The return address goes there, and what is below it is of the routine.
        for (word, has) in self.frame.iter_mut().enumerate() {
            if -4 * (word as i32 + 1) < esp {
                *has = Has::Other;
            }
        }
        let mut given = self.registers[EAX..=EDX].iter().chain(&self.frame);
        let is_right = match makes {
            true => self.registers[EAX] == Has::Class,
            false => given.all(|has| matches!(has, Has::Class | Has::Other)),
        };
        if !is_right {
            return None;
        }
        self.registers[EAX..=EDX].fill(Has::Other);
        if makes {
            self.registers[EAX] = Has::Object;
        }
        Some(())
    }

    /// Whether it is where the caller goes on, or where it jumps from there.
    fn is_back(&self) -> bool {
        self.registers[ESP] == Has::Frame(0)
    }
}

impl ObjectReader<'_, '_, '_> {
    /// Whether the `NewInstance` of `class`, or the one of a class below it unless it is `exact`, is in
    /// the files and is not known to give an object of the class that it receives.
    pub(super) fn has_odd_allocator(
        &mut self,
        class: ClassId,
        exact: bool,
        budget: &mut Budget,
    ) -> Result<bool> {
        if exact {
            let root = self.root(class, budget)?;
            return self.is_odd(class, root, budget);
        }
        if self.allocators.odd.is_none() {
            let odd = self.odd_allocators(budget)?;
            self.allocators.odd = Some(odd);
        }
        let odd = self.allocators.odd.as_deref().unwrap_or_default();
        budget.work(odd.len() as u64)?;
        let mut odd = odd.iter();
        Ok(odd.any(|&one| {
            crate::look();
            let below = self.classes().descends(one, class);
            below.is_some_and(|below| below.fact)
        }))
    }

    fn odd_allocators(&mut self, budget: &mut Budget) -> Result<Vec<ClassId>> {
        let classes = self.classes();
        let mut odd = Vec::new();
        // The classes of one line are together.
        let mut last = None;
        for &class in classes.in_order() {
            crate::look();
            budget.work(1)?;
            let top = classes.top(class).fact;
            let root = match last {
                Some((of, root)) if of == top => root,
                _ => self.root(class, budget)?,
            };
            last = Some((top, root));
            if self.is_odd(class, root, budget)? {
                budget.push(&mut odd, class)?;
            }
        }
        Ok(odd)
    }

    /// The `NewInstance` of the class at the top of the line of `class`, when that one has no parent.
    fn root(&self, class: ClassId, budget: &mut Budget) -> Result<Option<ImageVa>> {
        let top = self.classes().top(class).fact;
        if self.classes().parent(top).is_some() {
            return Ok(None);
        }
        Ok(match self.allocator(top, budget)? {
            Some(CellTarget::Address(root)) => Some(root.fact),
            _ => None,
        })
    }

    fn is_odd(
        &mut self,
        class: ClassId,
        root: Option<ImageVa>,
        budget: &mut Budget,
    ) -> Result<bool> {
        Ok(match self.allocator(class, budget)? {
            Some(CellTarget::Address(own)) => {
                let view = self.classes().set().images()[own.fact.image].view();
                budget.work(section_work(view))?;
                view.code_class(own.fact.va) == CodeClass::Code
                    && !self.gives_class(own.fact, root, DEPTH, budget)?
            }
            _ => false,
        })
    }

    /// Whether the routine at `code`, a `NewInstance`, gives an object of the class that it receives.
    fn gives_class(
        &mut self,
        code: ImageVa,
        root: Option<ImageVa>,
        depth: usize,
        budget: &mut Budget,
    ) -> Result<bool> {
        if root == Some(code) {
            return Ok(true);
        }
        let asked = (code, root, depth);
        let read = &self.allocators.read;
        if let Some(id) = read.find(hash(&asked), |(of, _)| *of == asked, budget)? {
            return Ok(read.get(id).1);
        }
        let mut gives = false;
        for name in PLAIN {
            gives = gives || self.classes().set().exports_as(code, name, budget)?;
        }
        if !gives && let Some(depth) = depth.checked_sub(1) {
            gives = self.walk(code, root, depth, budget)?;
        }
        let read = &mut self.allocators.read;
        read.add((asked, gives), |(asked, _)| hash(asked), budget)?;
        Ok(gives)
    }

    fn walk(
        &mut self,
        code: ImageVa,
        root: Option<ImageVa>,
        depth: usize,
        budget: &mut Budget,
    ) -> Result<bool> {
        let view = self.classes().set().images()[code.image].view();
        let mut decoder = match Decoder::new(view, budget) {
            Ok(decoder) => decoder,
            Err(DecodeError::Budget(error)) => return Err(error),
            Err(_) => return Ok(false),
        };
        let mut walk = Walk::new();
        let mut at = code.va;
        for _ in 0..INSTRUCTIONS {
            budget.work(STEP_WORK)?;
            let one = match decoder.decode(at, budget) {
                Ok(one) => one,
                Err(DecodeError::Budget(error)) => return Err(error),
                Err(_) => return Ok(false),
            };
            at = Va(at.0 + u64::from(one.len));
            let went_on = match one.flow {
                FlowControl::Return => {
                    return Ok(walk.is_back() && walk.registers[EAX] == Has::Object);
                }
                FlowControl::Next => walk.step(&one),
                FlowControl::Call | FlowControl::UnconditionalBranch => {
                    let Some(&OperandKind::NearBranch { target, .. }) =
                        one.operands().first().map(|operand| &operand.kind)
                    else {
                        return Ok(false);
                    };
                    let va = Va(target.into());
                    let makes = self.makes(ImageVa { va, ..code }, root, depth, budget)?;
                    if one.flow == FlowControl::UnconditionalBranch {
                        return Ok(makes && walk.is_back() && walk.registers[EAX] == Has::Class);
                    }
                    walk.call(makes)
                }
                _ => None,
            };
            if went_on.is_none() {
                return Ok(false);
            }
        }
        Ok(false)
    }

    /// Whether the routine at `code` gives an object of the class that it receives in EAX.
    fn makes(
        &mut self,
        code: ImageVa,
        root: Option<ImageVa>,
        depth: usize,
        budget: &mut Budget,
    ) -> Result<bool> {
        let set = self.classes().set();
        let code = match set.import_jump(code, budget)? {
            None => code,
            Some(CellTarget::Address(at)) => at.fact,
            Some(CellTarget::External(external)) => {
                return Ok(matches!(external.symbol, ImportTarget::Name { name, .. }
                    if name.ends_with(NAME) || name == INIT_NAME));
            }
            Some(CellTarget::Unreadable) => return Ok(false),
        };
        let view = set.images()[code.image].view();
        budget.work(section_work(view) + 1)?;
        let bytes = u32::try_from(code.va.0)
            .ok()
            .and_then(|at| bytes_at(view, at));
        if bytes.is_some_and(|bytes| bytes.starts_with(&INIT))
            || set.exports_as(code, INIT_NAME, budget)?
        {
            return Ok(true);
        }
        self.gives_class(code, root, depth, budget)
    }
}
