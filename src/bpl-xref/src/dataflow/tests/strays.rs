//! What the looks at the variables that get an address of the frame and at the tables of the classes
//! pay for.

use super::exposure::blocks;
use super::frame::Paid;
use crate::cfg::CfgResource;
use crate::dataflow::solve::{self, Fixpoint, Meter, Program, Unmetered, VisitOrder};
use crate::dataflow::state::{SPENT, search_work};
use crate::dataflow::strays::{self, Strays};
use crate::dataflow::{ClassTables, Sets, shown};
use crate::locate::Exhaustion;

/// Where the variables and the tables of these programs start.
const DATA: u32 = 0x40_9000;

fn hex(address: u32) -> String {
    address
        .to_le_bytes()
        .map(|byte| format!("{byte:02x}"))
        .concat()
}

/// Refuses the first payment over `units` and the first memory over `bytes`.
struct Most {
    units: u64,
    bytes: u64,
}

impl Meter for Most {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion> {
        let stop = Exhaustion::Cfg(CfgResource::Dataflow);
        self.units = self.units.checked_sub(units).ok_or(stop)?;
        Ok(())
    }

    fn hold(&mut self, bytes: u64) -> Result<(), Exhaustion> {
        let stop = Exhaustion::Cfg(CfgResource::Dataflow);
        (bytes <= self.bytes).then_some(()).ok_or(stop)
    }
}

/// A program and its fixed point.
struct Solved {
    program: Program,
    fixpoint: Fixpoint,
    sets: Sets,
}

impl Solved {
    fn new(text: &str) -> Self {
        let mut program = blocks(&[text], &[vec![]]).program;
        program.blocks[0].return_pop = text.ends_with("c3").then_some(0);
        Self::of(program)
    }

    fn of(program: Program) -> Self {
        let mut sets = Sets::default();
        let order = VisitOrder::ReversePostorder;
        let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
        Self {
            program,
            fixpoint,
            sets,
        }
    }

    /// Whether the function writes through what it takes back from a variable.
    fn takes_back(&self, meter: &mut dyn Meter) -> Result<bool, Exhaustion> {
        let code = shown::Code {
            program: &self.program,
            fixpoint: &self.fixpoint,
            sets: &self.sets,
        };
        SPENT.with(|spent| spent.set(0));
        let found = strays::with_variables(code, Strays::default(), meter)?;
        Ok(found.loses_frame())
    }
}

/// `mov ecx, esp`, and for each variable `mov [variable], ecx`, `mov eax, [another]` and
/// `mov [eax+edx], edx`. The last load is of the first variable when it `takes` one back.
fn variables(count: u32, takes: bool) -> Solved {
    let mut text = "8bcc".to_owned();
    for at in 0..count {
        let another = match takes && at + 1 == count {
            true => DATA,
            false => DATA + 8 * at + 4,
        };
        text += &format!(" 890d{} 8b05{} 891410", hex(DATA + 8 * at), hex(another));
    }
    Solved::new(&text)
}

#[test]
fn the_look_at_the_variables_grows_with_the_function() {
    for takes in [false, true] {
        let paid = |count| {
            let mut paid = Paid::default();
            let solved = variables(count, takes);
            assert_eq!(solved.takes_back(&mut paid).unwrap(), takes, "{count}");
            (paid.units, paid.held)
        };
        let [one, four, more] = [64, 256, 1024].map(paid);
        // The searches and the sort grow with the logarithm too.
        for (less, more) in [(one, four), (four, more)] {
            assert!(more.0 <= 5 * less.0, "{less:?} {more:?}");
            assert!(more.1 <= 4 * less.1, "{less:?} {more:?}");
        }
    }
}

#[test]
fn a_variable_is_looked_for_in_every_block() {
    for (at, taken) in [(DATA, true), (DATA + 4, false)] {
        // mov ecx, esp; mov [DATA], ecx, and mov eax, [at]; mov [eax+edx], edx
        let put = format!("8bcc 890d{}", hex(DATA));
        let takes = format!("8b05{} 891410", hex(at));
        let program = blocks(&[&put, &takes], &[vec![(1, false)], vec![]]).program;
        assert_eq!(Solved::of(program).takes_back(&mut Unmetered), Ok(taken));
    }
}

#[test]
fn the_look_at_the_variables_stops_on_a_quota() {
    let solved = variables(8, true);
    let mut paid = Paid::default();
    solved.takes_back(&mut paid).unwrap();
    let ask = |units, bytes| solved.takes_back(&mut Most { units, bytes });
    assert_eq!(ask(paid.units, paid.held), Ok(true));
    for units in 0..paid.units {
        assert!(ask(units, paid.held).is_err(), "{units}");
    }
    assert!(ask(paid.units, paid.held - 1).is_err());
}

/// What a block does with its stack and its return address, in the cases in which an answer shows no
/// difference or does not show why.
#[test]
fn a_block_notes_only_what_it_does_by_known_values() {
    type Says = fn(Strays) -> bool;
    let cases: [(&str, Says, &str, bool); 15] = [
        // mov ecx, [esp]; mov [esp], ecx; mov [esp+4*edx+64], edx; ret
        (
            "put back before a write that may be over it",
            Strays::changes_return,
            "8b0c24 890c24 89549440 c3",
            false,
        ),
        // mov [esp], ecx; the same
        (
            "changed before it",
            Strays::changes_return,
            "890c24 89549440 c3",
            true,
        ),
        // pop word [edx]; sub esp, 2; ret
        (
            "half of the return address",
            Strays::keeps_return,
            "668f02 83ec02 c3",
            false,
        ),
        // mov ecx, [esp]; mov [edx], cx
        (
            "half of a copy",
            Strays::keeps_return,
            "8b0c24 66890a",
            false,
        ),
        // mov ecx, [esp]; mov fs:[20], ecx, and with [esp+4]
        (
            "in the block of the thread",
            Strays::keeps_return,
            "8b0c24 64890d14000000",
            true,
        ),
        (
            "an argument there",
            Strays::keeps_return,
            "8b4c2404 64890d14000000",
            false,
        ),
        // mov ecx, [esp+4*edx-64]; shl ecx, 1, and after a call, which may have left any value there
        (
            "the bits of what may be an address",
            Strays::loses_frame,
            "8b4c94c0 d1e1",
            true,
        ),
        (
            "the same after a call",
            Strays::loses_frame,
            "known 8b4c94c0 d1e1",
            false,
        ),
        // mov ecx, [esp+4*edx-64]; add ecx, ecx
        (
            "twice what may be an address",
            Strays::loses_frame,
            "8b4c94c0 03c9",
            true,
        ),
        // mov ecx, esp; mov edx, esp; add ecx, edx, and add ecx, edx with no address in EDX
        (
            "a sum of two addresses",
            Strays::loses_frame,
            "8bcc 8bd4 03ca",
            true,
        ),
        ("a sum of one", Strays::loses_frame, "8bcc 03ca", false),
        // mov ecx, esp; mov edx, esp; sub esp, ecx; mov esp, edx
        (
            "the distance in ESP",
            Strays::loses_frame,
            "8bcc 8bd4 2be1 8be2",
            false,
        ),
        // mov ecx, esp; lea edx, [eax+ecx]
        (
            "an address as the index",
            Strays::loses_frame,
            "8bcc 8d1408",
            false,
        ),
        // mov ecx, esp; mov [edx], ecx; mov eax, [edx]; mov [eax], edx, and with a variable
        (
            "put where nothing tells",
            Strays::may_take_back,
            "8bcc 890a 8b02 8910",
            false,
        ),
        (
            "put in a variable",
            Strays::may_take_back,
            "8bcc 890d00904000 8b02 8910",
            true,
        ),
    ];
    for (name, says, text, expected) in cases {
        let solved = Solved::new(text);
        assert_eq!(says(solved.fixpoint.notes[0].strays), expected, "{name}");
    }
}

/// The RVA that the notes have of a write of `size` bytes at `address` in a program with `tables`,
/// and the work of the fixed point.
fn write(tables: &ClassTables, address: u32, size: usize) -> (Option<u32>, u64) {
    // nop; mov [address], al, ax or eax
    let opcode = ["", "a2", "66a3", "", "a3"][size];
    let mut program = blocks(&[&format!("90 {opcode}{}", hex(address))], &[vec![]]).program;
    program.tables = tables.clone();
    SPENT.with(|spent| spent.set(0));
    let mut paid = Paid::default();
    let order = VisitOrder::ReversePostorder;
    let mut sets = Sets::default();
    let fixpoint = solve::solve(&program, order, &mut paid, &mut sets).unwrap();
    assert!(
        fixpoint.notes[0]
            .over_table
            .is_none_or(|at| at == program.sites[1])
    );
    (fixpoint.notes[0].over_table, paid.units)
}

#[test]
fn a_write_looks_for_its_table_only_among_them() {
    // Each table has 16 bytes and there are 16 between two.
    let tables = |count: u32| {
        let all = (0..count).map(|at| (DATA + 32 * at, DATA + 32 * at + 16));
        ClassTables::new(all.collect())
    };
    let some = tables(5);
    for at in 0..5 {
        let start = DATA + 32 * at;
        for (address, size, over) in [
            (start - 4, 4, false),
            (start - 3, 4, true),
            (start - 1, 1, false),
            (start - 1, 2, true),
            (start, 1, true),
            (start + 12, 4, true),
            (start + 15, 1, true),
            (start + 16, 1, false),
        ] {
            let found = write(&some, address, size).0;
            assert_eq!(found.is_some(), over, "{at} {address:x} {size}");
        }
    }
    assert_eq!(write(&ClassTables::default(), DATA, 4).0, None);
    let nothing = write(&ClassTables::default(), DATA, 4).1;
    for count in [1, 16, 256, 4096] {
        let many = tables(count);
        let last = many[many.len() - 1].1;
        assert_eq!(write(&many, DATA, 4).1, nothing + search_work(many.len()));
        // One before the first or after the last pays for no search.
        assert_eq!(write(&many, DATA - 4, 4).1, nothing);
        assert_eq!(write(&many, last, 4).1, nothing);
    }
}

/// The step of the answer names the first of the writes.
#[test]
fn the_first_write_in_a_table_is_the_one_told() {
    // mov [DATA], eax in each of two blocks
    let write = format!("a3{}", hex(DATA));
    let mut program = blocks(&[&write, &write], &[vec![(1, false)], vec![]]).program;
    program.tables = ClassTables::new(vec![(DATA, DATA + 4)]);
    let mut sets = Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
    assert_eq!(fixpoint.notes[1].over_table, Some(program.sites[1]));
    let check = solve::check_stack(&program, &fixpoint, &mut Unmetered).unwrap();
    assert_eq!(check.over_table, Some(program.sites[0]));
}
