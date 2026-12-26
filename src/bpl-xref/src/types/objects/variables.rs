//! Of what class the variables of other modules seem to be.
//!
//! An import says where the address of a variable is, and no file says its
//! type. The calls that hand its value to a method as the object show it, so
//! all of those that the file has are read. The answer is only a candidate,
//! since a cast hands the value to a method of another class just the same.
//!
//! The way from the load of the address to the call is one straight line, and
//! a jump into the middle of it is not seen.

use super::ObjectReader;
use crate::cfg::search_work;
use crate::images::{CellTarget, ImageTables, ImageVa};
use crate::methods::bytes_at;
use crate::program::{ProgramSet, Supposing};
use crate::rtti::section_work;
use crate::symbols::{ImportSlot, Relocations, TableState};
use crate::types::{Alt, Class, TypeEvidence};
use crate::x86::{CodeSize, DecodeError, Decoder, FlowControl, GprMask, Instruction};
use crate::x86::{Mnemonic, OperandKind, Register};
use crate::{Budget, Result, Va};

/// The calls of a file that hand the value of a variable to the methods of a
/// class.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Uses {
    pub class: Class,
    pub calls: usize,
    /// The first of them.
    pub first: Va,
    /// Whether the image has the class or imports it. Without that a name says
    /// the same of a routine of a unit with a dot in its name.
    pub is_class: bool,
    program: ProgramSet,
}

/// The variables that give a class to what the callers of a routine pass.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Through {
    /// The first one by its cell.
    pub cell: ImageVa,
    /// Whether there are others.
    pub others: bool,
}

impl Through {
    pub(super) fn of(cell: ImageVa) -> Self {
        let others = false;
        Self { cell, others }
    }

    /// Both together. It is the same in any order.
    pub fn join(one: Option<Self>, other: Option<Self>) -> Option<Self> {
        let (Some(one), Some(other)) = (one, other) else {
            return one.or(other);
        };
        Some(Self {
            cell: one.cell.min(other.cell),
            others: one.others || other.others || one.cell != other.cell,
        })
    }
}

/// What the calls of a file say of a variable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Variable {
    /// No call says anything.
    Unknown,
    /// All of them are of one class.
    Of(Uses),
    /// Some are of another class, and nothing says which of them had a cast.
    /// The two that come first.
    Several(Uses, Uses),
}

/// What is known of the variables, and what it takes to know more.
#[derive(Default)]
pub(super) struct Variables<'a> {
    /// Whether the calls are read. Without them no variable has a class.
    pub(super) wanted: bool,
    images: Vec<Places<'a>>,
    /// In the order of the cells.
    known: Vec<(ImageVa, Variable)>,
}

/// Where one image has the addresses of the slots of its import table.
struct Places<'a> {
    image: usize,
    /// The slot and the place, in order. None when the relocations were not all
    /// read.
    places: Vec<(Va, Va)>,
    /// `None` when the image has no code that can be read.
    decoder: Option<Decoder<'a>>,
}

impl Variables<'_> {
    /// What was found of the variable whose address is in `cell`. Costs nothing
    /// when the calls are not read.
    pub(super) fn get(&self, cell: ImageVa, budget: &mut Budget) -> Result<Option<Variable>> {
        if !self.wanted {
            return Ok(None);
        }
        budget.work(search_work(self.known.len()))?;
        let at = self.known.binary_search_by(|(known, _)| {
            crate::look();
            known.cmp(&cell)
        });
        Ok(at.ok().map(|at| self.known[at].1))
    }
}

impl ObjectReader<'_, '_, '_> {
    /// What the calls of the image of `cell` say of the variable whose address
    /// the loader writes there. Only the slot of an import has one.
    pub(super) fn variable(&mut self, cell: ImageVa, budget: &mut Budget) -> Result<Variable> {
        if !self.variables.wanted {
            return Ok(Variable::Unknown);
        }
        if let Some(known) = self.variables.get(cell, budget)? {
            return Ok(known);
        }
        let tables = &self.classes().set().images()[cell.image];
        budget.work(tables.cell_work())?;
        let slot = tables.view().va_to_rva(cell.va);
        if slot.is_none_or(|slot| tables.imports().by_slot(slot).is_none()) {
            return Ok(Variable::Unknown);
        }
        let found = self.uses(cell, budget)?;
        let known = &mut self.variables.known;
        let at = known.partition_point(|(other, _)| *other < cell);
        budget.work(search_work(known.len()) + (known.len() - at) as u64 / 4)?;
        budget.push(known, (cell, found))?;
        known[at..].rotate_right(1);
        Ok(found)
    }

    fn uses(&mut self, cell: ImageVa, budget: &mut Budget) -> Result<Variable> {
        let set = self.classes().set();
        let at = match self
            .variables
            .images
            .iter()
            .position(|of| of.image == cell.image)
        {
            Some(at) => at,
            None => {
                let places = Places::read(cell.image, &set.images()[cell.image], budget)?;
                budget.push(&mut self.variables.images, places)?;
                self.variables.images.len() - 1
            }
        };
        let Places {
            places, decoder, ..
        } = &mut self.variables.images[at];
        let Some(decoder) = decoder else {
            return Ok(Variable::Unknown);
        };
        budget.work(search_work(places.len()))?;
        let first = places.partition_point(|&(slot, _)| {
            crate::look();
            slot < cell.va
        });
        let mut uses = Vec::new();
        for &(slot, place) in &places[first..] {
            budget.work(1)?;
            crate::look();
            if slot != cell.va {
                break;
            }
            let view = set.images()[cell.image].view();
            let Some((call, target)) = handed(decoder, view, slot, place, budget)? else {
                continue;
            };
            let code = ImageVa {
                image: cell.image,
                va: target,
            };
            let target = set.import_jump(code, budget)?;
            let target = target.unwrap_or(CellTarget::Address(Supposing {
                fact: code,
                program: ProgramSet::EMPTY,
            }));
            let received = self.entries.called(cell.image, target, None, budget)?.eax;
            let Some((found, evidence)) = received.hint() else {
                continue;
            };
            // A constructor can receive a class too.
            let &[Alt::Instance { class, .. }] = found.alts() else {
                continue;
            };
            let proven = match evidence {
                TypeEvidence::Proven(basis) => Some(basis.program),
                _ => None,
            };
            budget.push(&mut uses, (class, call, proven))?;
        }
        budget.sort(uses.len())?;
        uses.sort_unstable_by_key(|&(class, call, _)| (class, call));
        // Only a use that is proven gives a class, and any other one can deny
        // it.
        let (mut found, mut other): (Option<Uses>, Option<Uses>) = (None, None);
        let mut denied: [Option<Uses>; 2] = [None; 2];
        for of in uses.chunk_by(|one, next| one.0 == next.0) {
            budget.work(of.len() as u64)?;
            let proven = of
                .iter()
                .filter_map(|&(_, call, proven)| Some((call, proven?)));
            let count = proven.clone().count();
            let (class, first, _) = of[0];
            let own = Uses {
                class,
                calls: if count == 0 { of.len() } else { count },
                first: proven.clone().next().map_or(first, |(call, _)| call),
                is_class: match class {
                    Class::Known(_) => true,
                    Class::External(class) => self.entries.symbols().is_first(class),
                },
                program: proven.fold(ProgramSet::EMPTY, |all, (_, one)| all.union(one)),
            };
            if count == 0 {
                keep_first(&mut denied, own);
                continue;
            }
            let mut both = [found, other];
            keep_first(&mut both, own);
            [found, other] = both;
        }
        Ok(match (found, other.or(denied[0])) {
            (None, _) => Variable::Unknown,
            (Some(one), None) => Variable::Of(one),
            (Some(one), Some(other)) => Variable::Several(one, other),
        })
    }
}

impl Uses {
    pub(super) fn program(&self) -> ProgramSet {
        self.program
    }
}

/// Puts `one` among the two that come first in the file.
fn keep_first(both: &mut [Option<Uses>; 2], one: Uses) {
    let place = |uses: &Option<Uses>| uses.map_or(Va(u64::MAX), |uses| uses.first);
    if one.first < place(&both[0]) {
        both[1] = both[0].replace(one);
    } else if one.first < place(&both[1]) {
        both[1] = Some(one);
    }
}

impl<'a> Places<'a> {
    fn read(image: usize, tables: &ImageTables<'a>, budget: &mut Budget) -> Result<Self> {
        let decoder = match Decoder::new(tables.view(), budget) {
            Ok(decoder) => Some(decoder),
            Err(DecodeError::Budget(error)) => return Err(error),
            Err(_) => None,
        };
        let mut places = Vec::new();
        if decoder.is_some() {
            let (view, imports) = (tables.view(), tables.imports());
            let slots = || imports.entries().map(|(_, import)| import.slot);
            budget.work(2 * imports.slot_records() as u64)?;
            let first = slots().min().and_then(|slot| view.rva_to_va(slot));
            let last = slots().max().and_then(|slot| view.rva_to_va(slot));
            let known = 2 * section_work(view) + 2 * search_work(imports.slot_records());
            let status = Relocations::scan_highlow(view, budget, |budget, place| {
                budget.work(section_work(view))?;
                let bytes = view.mapped_part(place);
                let bytes =
                    bytes.and_then(|(first, bytes)| bytes.get((place.0 - first.0) as usize..));
                let Some((&slot, _)) = bytes.and_then(|bytes| bytes.split_first_chunk()) else {
                    return Ok(());
                };
                let slot = Va(u32::from_le_bytes(slot).into());
                // Almost no address of an image is one of these.
                if Some(slot) < first || Some(slot) > last {
                    return Ok(());
                }
                budget.work(known)?;
                let one = view.va_to_rva(slot).map(|slot| imports.slot_at(slot));
                if one.is_none_or(|one| one == ImportSlot::NotImport) {
                    return Ok(());
                }
                if let Some(place) = view.rva_to_va(place) {
                    budget.push(&mut places, (slot, place))?;
                }
                Ok(())
            })?;
            // A call left out could be one that denies the class.
            if status.state() != TableState::Complete {
                places.clear();
            }
            budget.sort(places.len())?;
            places.sort_unstable();
        }
        Ok(Self {
            image,
            places,
            decoder,
        })
    }
}

/// The first call after the instruction that loads the address in `slot`, which
/// it has at `place`, and where it goes. `None` unless the value of the
/// variable is in EAX there.
fn handed(
    decoder: &mut Decoder<'_>,
    view: &crate::PeView<'_>,
    slot: Va,
    place: Va,
    budget: &mut Budget,
) -> Result<Option<(Va, Va)>> {
    budget.work(section_work(view) + 1)?;
    let before = u32::try_from(place.0 - 2)
        .ok()
        .and_then(|at| bytes_at(view, at));
    // `mov eax, [slot]` has an encoding of its own.
    let start = match before {
        Some(&[_, 0xA1, ..]) => Va(place.0 - 1),
        Some(&[0x8B, form, ..]) if form & 0xC7 == 0x05 => Va(place.0 - 2),
        _ => return Ok(None),
    };
    // The registers with the address and those with the value.
    let (mut address, mut value) = (GprMask::default(), GprMask::default());
    let mut at = start;
    loop {
        let ins = match decoder.decode(at, budget) {
            Ok(ins) => ins,
            Err(DecodeError::Budget(error)) => return Err(error),
            Err(_) => return Ok(None),
        };
        if ins.flow == FlowControl::Call {
            return Ok(match ins.operands() {
                [to] if value.contains(Register::EAX) => match to.kind {
                    OperandKind::NearBranch { target, .. } => Some((at, Va(target.into()))),
                    _ => None,
                },
                _ => None,
            });
        }
        if ins.flow != FlowControl::Next || !ins.lists_its_changes() {
            return Ok(None);
        }
        let (mut to_address, mut to_value) = (None, None);
        if let Some((to, from)) = moved(&ins) {
            match from {
                From::Register(from) => {
                    to_address = address.contains(from).then_some(to);
                    to_value = value.contains(from).then_some(to);
                }
                From::Cell(cell) => to_address = (at == start && cell == slot).then_some(to),
                From::At(from) => to_value = address.contains(from).then_some(to),
            }
        }
        // It has the conditional writes too.
        let written = ins.access.write_gpr.0;
        address.0 &= !written;
        value.0 &= !written;
        to_address.into_iter().for_each(|to| address.insert(to));
        to_value.into_iter().for_each(|to| value.insert(to));
        if address.0 | value.0 == 0 {
            return Ok(None);
        }
        at = Va(at.0 + u64::from(ins.len));
    }
}

/// What a `mov` reads.
enum From {
    Register(Register),
    Cell(Va),
    /// The dword that a register has the address of.
    At(Register),
}

/// The register that `ins`, a `mov` of 32 bits, writes and what it reads.
fn moved(ins: &Instruction) -> Option<(Register, From)> {
    let ([to, from], Mnemonic::Mov) = (ins.operands(), ins.mnemonic) else {
        return None;
    };
    let OperandKind::Register(to) = to.kind else {
        return None;
    };
    if !to.is_gpr32() {
        return None;
    }
    let from = match from.kind {
        OperandKind::Register(from) if from.is_gpr32() => From::Register(from),
        OperandKind::Memory(from)
            if from.segment_prefix == Register::None
                && from.index == Register::None
                && from.address_size == CodeSize::Code32 =>
        {
            match (from.base, from.displacement) {
                (Register::None, cell) => From::Cell(Va(cell.into())),
                (base, 0) => From::At(base),
                _ => return None,
            }
        }
        _ => return None,
    };
    Some((to, from))
}
