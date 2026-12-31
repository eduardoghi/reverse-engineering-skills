//! What last changed a stack position, on programs written by hand.

use super::exposure::{Solution, blocks, random_program};
use super::interpreter::{Random, Sample};
use crate::Va;
use crate::cfg::CfgResource;
use crate::dataflow::defs::DefSite;
use crate::dataflow::frame::classes::{self, Code};
use crate::dataflow::frame::events;
use crate::dataflow::frame::exposure::{BATCH, Pass};
use crate::dataflow::frame::local_ceiling;
use crate::dataflow::frame::solve::{self, Counts, Frame, Leaf, Local, LocalSite, StoredFrom};
use crate::dataflow::frame::space::Space;
use crate::dataflow::hypotheses::Hypothesis;
use crate::dataflow::solve::{Meter, Unmetered};
use crate::dataflow::state::{DEFERRED, SPENT};
use crate::locate::Exhaustion;
use crate::program::{ProgramSet, Supposition};
use crate::test_alloc;
use StoredFrom::{Constant, Register};

/// The general registers, in the order of their numbers.
const NAMES: [&str; 8] = ["eax", "ebx", "ecx", "edx", "esi", "edi", "esp", "ebp"];

/// What the pass says of each load of `sample`, by its operation.
pub(super) fn locals_of(
    sample: &Sample,
    meter: &mut dyn Meter,
) -> Vec<Option<Result<Local, Exhaustion>>> {
    let asked: Vec<u32> = (0..sample.program.ops.len() as u32).collect();
    locals_in(&Solution::of(sample), &asked, meter)
}

/// What the pass says of each of the operations `asked` of `solution`.
pub(super) fn locals_in(
    solution: &Solution<'_>,
    asked: &[u32],
    meter: &mut dyn Meter,
) -> Vec<Option<Result<Local, Exhaustion>>> {
    let code = solution.code();
    let space = Space::of(code, &mut Unmetered).unwrap();
    let classes = classes::classes(code, &space, &mut Unmetered).unwrap();
    let pass = Pass::new(code, &space, &classes, &solution.cleanup, &mut Unmetered).unwrap();
    let frame = Frame::new(code, &space, &pass, 0, &mut Unmetered).unwrap();
    solve::locals(&frame, asked, meter).unwrap().0
}

/// The names of the definitions of what the last operation of `texts` reads. An operation is
/// named by its place in the program, from one.
fn read(texts: &[&str], edges: &[Vec<(u32, bool)>]) -> (Vec<String>, Vec<&'static str>) {
    let sample = blocks(texts, edges);
    let local = last(&sample);
    let mut sites: Vec<String> = local.sites.iter().map(|site| name(&sample, site)).collect();
    if local.sites.is_unknown() {
        sites.push("unknown".into());
    }
    let program = local.sites.rest.program.iter().map(Supposition::as_str);
    let values = local.sites.rest.hypotheses.iter().map(Hypothesis::as_str);
    let mut rest: Vec<_> = values.chain(program).collect();
    // The two that are one for who reads an answer.
    rest.sort_unstable();
    rest.dedup();
    (sites, rest)
}

fn last(sample: &Sample) -> Local {
    let last = locals_of(sample, &mut Unmetered).pop().unwrap();
    last.expect("a load at a known position").unwrap()
}

fn place(sample: &Sample, va: Va) -> usize {
    let sites = &sample.program.sites;
    sites.binary_search(&(va.0 as u32)).unwrap() + 1
}

fn name(sample: &Sample, site: LocalSite) -> String {
    match site {
        LocalSite::Initial => "initial".into(),
        LocalSite::Argument => "argument".into(),
        LocalSite::HandlerEntry(va) => format!("handler {}", place(sample, va)),
        LocalSite::Stored(va, from) => {
            let from = match from {
                Register(reg) => NAMES[usize::from(reg)].into(),
                Constant(value) => format!("{value}"),
                StoredFrom::Memory => "memory".into(),
            };
            format!("{} = {from}", place(sample, va))
        }
        LocalSite::Cut(va, _) => format!("{} cuts", place(sample, Va(u64::from(va)))),
        LocalSite::Lost(va) => format!("{} may write", place(sample, Va(va.into()))),
        LocalSite::Left(va, _) => format!("{} leaves", place(sample, Va(va.into()))),
        LocalSite::Touched(va) => format!("{} touches", place(sample, va)),
    }
}

/// The frame has six operations.
#[test]
fn a_load_finds_what_last_changed_its_position() {
    const READ: &str = "8b4df0"; // mov ecx, [ebp-16]
    const SET: &str = "c745f005000000"; // mov dword ptr [ebp-16], 5
    let private = "private-locals";
    let (up, below) = ("upward-blocks", "stack-below-locals");
    let abi = "abi-assumed";
    let cases: &[(&str, &str, &[&str], &[&str])] = &[
        // After a call the place of the load itself rests on EBP.
        ("nothing", "", &["initial"], &[]),
        ("a constant", SET, &["7 = 5"], &[]),
        ("mov [ebp-16], ebx", "895df0", &["7 = ebx"], &[]),
        ("the last one", "c745f005000000 895df0", &["8 = ebx"], &[]),
        (
            "another position",
            "c745f005000000 895dec 895df4",
            &["7 = 5"],
            &[],
        ),
        (
            "mov byte ptr [ebp-13], 1",
            "c745f005000000 c645f301",
            &["8 touches"],
            &[],
        ),
        (
            "mov byte ptr [ebp-17], 1",
            "c745f005000000 c645ef01",
            &["7 = 5"],
            &[],
        ),
        (
            "mov byte ptr [ebp-12], 1",
            "c745f005000000 c645f401",
            &["7 = 5"],
            &[],
        ),
        (
            "mov [ebp-18], ebx",
            "c745f005000000 895dee",
            &["8 touches"],
            &[],
        ),
        (
            "add dword ptr [ebp-16], 1",
            "c745f005000000 8345f001",
            &["8 touches"],
            &[],
        ),
        // No address of the frame left, so EBX and what the memory gives are none.
        (
            "mov [ebx], ecx",
            "c745f005000000 890b",
            &["7 = 5"],
            &[private],
        ),
        (
            "mov ebx, [ebx]; mov [ebx], ecx",
            "c745f005000000 8b1b 890b",
            &["7 = 5"],
            &[private],
        ),
        (
            "a call",
            "c745f005000000 known",
            &["7 = 5"],
            &[abi, private],
        ),
        (
            "an address below leaves",
            "c745f005000000 8d45ec known",
            &["9 touches"],
            &[abi],
        ),
        (
            "an address above leaves",
            "c745f005000000 8d45f4 known",
            &["7 = 5"],
            &[abi, private, up],
        ),
        (
            "the write after an address left",
            "8d45f0 known c745f005000000",
            &["9 = 5"],
            &[abi],
        ),
        (
            "and a call after it",
            "8d45f0 known c745f005000000 known",
            &["10 touches"],
            &[abi],
        ),
        // An address of the frame that left comes back, and the write starts below it.
        (
            "mov ebx, [ebx]; mov [ebx-8], ecx",
            "c745f005000000 8d45f4 known 8b1b 894bf8",
            &["11 touches"],
            &[abi],
        ),
        (
            "mov ebx, [ebx]; mov [ebx], ecx after an address above left",
            "c745f005000000 8d45f4 known 8b1b 890b",
            &["7 = 5"],
            &[abi, private, up],
        ),
        // The code shows which address of the frame comes back.
        (
            "mov [0x404000], address above; mov esi, [0x404000]; mov [esi], ecx",
            "c745f005000000 8d5df4 891d00404000 8b3500404000 890e",
            &["7 = 5"],
            &[private, up],
        ),
        (
            "the same, and sub esi, 4",
            "c745f005000000 8d5df4 891d00404000 8b3500404000 83ee04 890e",
            &["12 touches"],
            &[],
        ),
        (
            "the same, and sub esi, 4; mov [esi+4], ecx",
            "c745f005000000 8d5df4 891d00404000 8b3500404000 83ee04 894e04",
            &["7 = 5"],
            &[private, up],
        ),
        (
            "the same, and add esi, eax",
            "c745f005000000 8d5df4 891d00404000 8b3500404000 01c6 890e",
            &["12 touches"],
            &[],
        ),
        (
            "lea eax, address above; call gives; sub eax, 4; mov [eax], ecx",
            "c745f005000000 8d45f4 gives 83e804 8908",
            &["11 touches"],
            &[abi],
        ),
        (
            "call known; pop ecx until the position; push 9",
            "c745f005000000 lost 59 59 59 59 6a09",
            &["13 touches"],
            &[abi],
        ),
        (
            "mov gs:[20], eax",
            "c745f005000000 65a314000000",
            &["8 touches"],
            &[],
        ),
        // The operation of clzero does not say where it writes.
        ("clzero", "c745f005000000 0f01fc", &["8 touches"], &[]),
        // What a call leaves in ECX may be what the function had there.
        (
            "lea ecx, [ebp-12]; call known; mov [ecx], ebx",
            "c745f005000000 8d4df4 known 8919",
            &["10 touches"],
            &[abi],
        ),
        (
            "a push with an unknown ESP",
            "c745f005000000 lost 6a09",
            &["7 = 5"],
            &[abi, private, below],
        ),
        // A callee that raises the stack makes the last name false.
        (
            "a call with an unknown ESP",
            "c745f005000000 6a01 lost known 6a09",
            &["7 = 5"],
            &[abi, private, below],
        ),
        (
            "a push after sub esp, eax",
            "c745f005000000 29c4 6a09",
            &["9 touches"],
            &[],
        ),
        (
            "a call after sub esp, eax",
            "c745f005000000 29c4 known",
            &["9 touches"],
            &[abi],
        ),
        (
            "a push after the function gave the space back",
            "8d65f4 lost c745f005000000 6a09",
            &["10 touches"],
            &[abi],
        ),
        (
            "mov ebx, [ebx]; mov [ebx], ecx after a call with an unknown ESP",
            "lost known c745f005000000 8b1b 890b",
            &["9 = 5"],
            &[abi, private, below],
        ),
        // The address that leaves has its place from an ESP that rests on a hypothesis, and the
        // EBP of the load does not.
        (
            "call guessed; lea ecx, [esp+16]; mov [ebx], ecx",
            "guessed 8d4c2410 890b c745f005000000 8b1b 890b",
            &["10 = 5"],
            &[abi, private, up],
        ),
        (
            "a call that uses the frame",
            "c745f005000000 nested",
            &["8 touches"],
            &[abi],
        ),
        // The second stosd writes 4 bytes after or before the first one, as the flag points.
        (
            "lea edi, [ebp-12]; stosd; stosd",
            "c745f005000000 8d7df4 ab ab",
            &["10 touches"],
            &[],
        ),
        (
            "lea edi, [ebp-20]; stosd; stosd",
            "c745f005000000 8d7dec ab ab",
            &["10 touches"],
            &[],
        ),
        (
            "lea edi, [ebp-24]; stosd; stosd",
            "c745f005000000 8d7de8 ab ab",
            &["7 = 5"],
            &[],
        ),
        ("add esp, 32", "c745f005000000 83c420", &["8 touches"], &[]),
        // lea esp, [ebp-28] after a call that loses ESP keeps what is above it.
        (
            "back to a known ESP",
            "c745f005000000 lost 8d65e4 6a09",
            &["7 = 5"],
            &[abi, private, below],
        ),
    ];
    for &(what, text, sites, rest) in cases {
        let (found, on) = read(&[&format!("FRAME {text} {READ}")], &[vec![]]);
        assert_eq!(found, sites, "{what}");
        assert_eq!(on, rest, "{what}");
    }
}

/// An answer rests also on what the place of an address that left rests on. The hypothesis here is
/// one that needs no call, since after a call the place of the load rests on the callee by itself.
#[test]
fn an_answer_rests_on_the_place_of_what_left() {
    // mov [ebp+8], 8; mov [ebx], ecx; mov eax, [ebp+8]; lea ecx, [ebp+eax-20]
    let address = "c7450808000000 890b 8b4508 8d4c05ec";
    // mov ds:[0x2000], ecx
    let leaves = "890d00200000";
    // mov [ebp-16], 5; mov [ebx], edx; mov ecx, [ebp-16]. What a load gives after the address left
    // rests on the hypothesis by itself, and EBX does not.
    let after = "c745f005000000 8913 8b4df0";
    let of = |text: &str| {
        let (found, on) = read(&[&format!("FRAME {text} {after}")], &[vec![]]);
        assert!(found.len() == 1 && found[0].ends_with(" = 5"), "{found:?}");
        on.contains(&"no-alias")
    };
    assert!(!of(address));
    assert!(of(&format!("{address} {leaves}")));
}

/// What a push writes may be an argument of a call, and the space that comes back is another one.
#[test]
fn a_call_takes_what_a_push_wrote() {
    // mov ecx, [esp] and pop ecx.
    for (what, text, sites) in [
        ("push 5", "6a05 8b0c24", "7 = 5"),
        ("push ebx; pop ecx", "53 59", "7 = ebx"),
        ("push 5; call", "6a05 known 8b0c24", "8 touches"),
        ("push 5; call; call", "6a05 known known 8b0c24", "9 touches"),
        (
            "push 5; mov [esp], 6; call",
            "6a05 c7042406000000 known 8b0c24",
            "8 = 6",
        ),
        (
            "sub esp, 8; mov [esp], 5; call cleans",
            "83ec08 c7042405000000 cleans 8b4c24f8",
            "9 touches",
        ),
        ("push 5; pop eax; push ebx", "6a05 58 53 8b0c24", "9 = ebx"),
        ("sub esp, 4", "83ec04 8b0c24", "initial"),
        (
            "push 5; pop eax; sub esp, 4",
            "6a05 58 83ec04 8b0c24",
            "8 touches",
        ),
    ] {
        let (found, _) = read(&[&format!("FRAME {text}")], &[vec![]]);
        assert_eq!(found, [sites], "{what}");
    }
    // The push is in the block before.
    let (found, _) = read(&["FRAME 6a05", "known 8b0c24"], &[vec![(1, false)], vec![]]);
    assert_eq!(found, ["8 touches"]);
}

#[test]
fn an_argument_is_known_apart() {
    // mov ecx, [ebp+8], after nothing, a call and a write of the function.
    let (found, on) = read(&["FRAME 8b4d08"], &[vec![]]);
    assert_eq!((found[0].as_str(), on.len()), ("argument", 0));
    let (found, on) = read(&["FRAME known 8b4d08"], &[vec![]]);
    assert_eq!(found, ["argument"]);
    assert_eq!(on, ["abi-assumed", "no-alias", "private-locals"]);
    let (found, _) = read(&["FRAME 895d08 8b4d08"], &[vec![]]);
    assert_eq!(found, ["7 = ebx"]);
    // mov [ebx], ecx, where EBX may be the address of an argument.
    let (found, on) = read(&["FRAME 895d08 890b 8b4d08"], &[vec![]]);
    assert_eq!(
        (found[0].as_str(), &on[..]),
        ("7 = ebx", &["no-alias", "private-locals"][..])
    );
    // mov ecx, [ebp+1], with bytes of the return address.
    let (_, on) = read(&["FRAME known 8b4d01"], &[vec![]]);
    assert_eq!(on, ["abi-assumed", "no-alias", "private-locals"]);
}

/// The union over the paths, up to four, and a handler, which is one more.
#[test]
fn the_paths_unite() {
    let set = |value: u8| format!("c745f0{value:02x}000000");
    let read_there = "8b4df0";
    let fork = [vec![(1, false), (2, false)], vec![(2, false)], vec![]];
    let texts = [&format!("FRAME {}", set(1)), &*set(2), read_there];
    assert_eq!(read(&texts, &fork).0, ["7 = 1", "8 = 2"]);
    // A loop where the write comes after the load.
    let turn = [vec![(1, false)], vec![(1, false), (2, false)], vec![]];
    let texts = [
        &format!("FRAME {}", set(1)),
        &*format!("8b5df0 {}", set(2)),
        read_there,
    ];
    assert_eq!(read(&texts, &turn).0, ["9 = 2"]);
    let sample = blocks(&texts, &turn);
    let inside = locals_of(&sample, &mut Unmetered)[7].unwrap().unwrap();
    let inside: Vec<_> = inside
        .sites
        .iter()
        .map(|site| name(&sample, site))
        .collect();
    assert_eq!(inside, ["7 = 1", "9 = 2"]);
    // Five of them are too many.
    let mut texts = vec!["FRAME".to_string()];
    let mut edges = vec![(1..=5).map(|to| (to, false)).collect::<Vec<_>>()];
    for value in 1..=5 {
        texts.push(set(value));
        edges.push(vec![(6, false)]);
    }
    texts.push(read_there.into());
    edges.push(vec![]);
    let of = |texts: &[String], edges: &[_]| {
        read(&texts.iter().map(String::as_str).collect::<Vec<_>>(), edges)
    };
    assert_eq!(of(&texts, &edges), (vec!["unknown".to_string()], vec![]));
    edges[0].pop();
    assert_eq!(of(&texts, &edges).0, ["7 = 1", "8 = 2", "9 = 3", "10 = 4"]);
    // A handler starts with something else in every position.
    let edges = [vec![(1, false), (2, true)], vec![], vec![]];
    let texts = [&format!("FRAME {} OPEN", set(1)), "90", read_there];
    let mut sample = blocks(&texts, &edges);
    // The push of EBP of the record, which the RTL gives back.
    sample.program.blocks[0].saves_ebp = Some(8);
    let local = last(&sample);
    let handler = Va(sample.program.sites[13].into());
    assert_eq!(local.sites.single(), Some(LocalSite::HandlerEntry(handler)));
    assert!(!local.sites.is_unknown());
}

/// The compilers reserve and clear many locals with a loop of pushes, whose ESP nobody knows.
#[test]
fn the_loop_of_the_prologue_leaves_what_it_pushes() {
    // push ebp; mov ebp, esp; mov ecx, 4; push 0; push 0; dec ecx; jne; mov ecx, [ebp-16]
    let edges = [vec![(1, false)], vec![(1, false), (2, false)], vec![]];
    let texts = ["55 89e5 b904000000", "6a00 6a00 49", "8b4df0"];
    let (found, on) = read(&texts, &edges);
    assert_eq!(found, ["initial"]);
    assert_eq!(on, ["stack-below-locals"]);
}

/// The record that `ClassCreate` links, 16 bytes at the ESP of the call.
#[test]
fn the_call_of_a_constructor_changes_the_sixteen_bytes() {
    for (offset, sites) in [
        ("e8", vec!["7 = 5"]),
        ("e4", vec!["7 = 5"]),
        // add esp, -10h; the call has its ESP at [ebp-44].
        ("e0", vec!["9 touches"]),
        ("d4", vec!["9 touches"]),
    ] {
        let text = format!("FRAME c745{offset}05000000 83c4f0 links 8b4d{offset}");
        assert_eq!(read(&[&text], &[vec![]]).0, sites, "{offset}");
    }
}

/// Where the value of each load was before it went through the stack.
#[test]
fn a_chain_ends_at_what_is_no_load_of_the_frame() {
    let leaves = |text: &str| {
        let sample = blocks(&[&format!("FRAME {text}")], &[vec![]]);
        let leaves = last(&sample).leaves.unwrap();
        assert!(!leaves.is_unknown(), "{text}");
        let one = |leaf| match leaf {
            Leaf::Local(site) => name(&sample, site),
            Leaf::Register(DefSite::Operation(va, reg)) => {
                format!("{} of {}", NAMES[usize::from(reg)], place(&sample, va))
            }
            Leaf::Register(DefSite::Entry(reg)) => NAMES[usize::from(reg)].into(),
            Leaf::Register(DefSite::HandlerEntry(..)) => "handler".into(),
        };
        leaves.iter().map(one).collect::<Vec<_>>()
    };
    let cases = [
        ("mov [ebp-16], ebx", "895df0 8b4df0", "ebx"),
        ("a call gives it", "known 8945f0 8b4df0", "eax of 7"),
        // mov ebx, [ebp-16]; mov [ebp-20], ebx
        (
            "two stores",
            "known 8945f0 8b5df0 895dec 8b4dec",
            "eax of 7",
        ),
        ("a constant", "c745f005000000 8b5df0 895dec 8b4dec", "7 = 5"),
        ("push and pop", "known 50 5b 895dec 8b4dec", "eax of 7"),
        ("a load of elsewhere", "8b18 895dec 8b4dec", "ebx of 7"),
        ("an argument", "8b5d08 895dec 8b4dec", "argument"),
    ];
    for (what, text, leaf) in cases {
        assert_eq!(leaves(text), [leaf], "{what}");
    }
}

/// A load whose value only comes from itself has no leaf of its own.
#[test]
fn a_way_that_comes_back_adds_nothing() {
    // mov [ebp-16], 5; then mov ebx, [ebp-16]; mov [ebp-16], ebx in a loop.
    let edges = [vec![(1, false)], vec![(1, false), (2, false)], vec![]];
    let texts = ["FRAME c745f005000000", "8b5df0 895df0", "8b4df0"];
    let sample = blocks(&texts, &edges);
    let local = last(&sample);
    assert_eq!(
        local.sites.single().map(|site| name(&sample, site)),
        Some("9 = ebx".into())
    );
    let leaves = local.leaves.unwrap();
    let only = Leaf::Local(LocalSite::Stored(
        Va(sample.program.sites[6].into()),
        Constant(5),
    ));
    assert_eq!(leaves.single(), Some(only));
}

/// Every name of the chain is in what its leaves rest on.
#[test]
fn a_chain_rests_on_what_each_part_of_it_does() {
    // The value waits in [ebp-16] through a call and in [ebp-20] through no one.
    let sample = blocks(
        &["FRAME c745f005000000 known 8b5df0 895dec 8b4dec"],
        &[vec![]],
    );
    let local = last(&sample);
    assert_eq!(local.sites.rest.program, ProgramSet::EMPTY);
    let leaves = local.leaves.unwrap().rest;
    assert_eq!(leaves.program, ProgramSet::of(Supposition::PrivateLocals));
    assert!(leaves.hypotheses.contains(Hypothesis::AbiAssumed));
}

/// Checks at each payment that what was done until then was paid, and tells the counting
/// allocator what was reserved. From when `loose` gets to zero, a step has to be paid right before
/// it, so what a step did not use pays for no other one, but for what was paid for a later step.
#[derive(Default)]
pub(super) struct Watched {
    pub units: u64,
    held: u64,
    /// Reservations left before the strict steps.
    loose: u32,
    /// What was paid since the last step, and the work done until then.
    credit: u64,
    done: u64,
}

impl Watched {
    /// Without strict steps, over `held` bytes reserved before.
    pub(super) fn over(held: u64) -> Self {
        Watched {
            held,
            loose: u32::MAX,
            ..Watched::default()
        }
    }

    pub(super) fn held(&self) -> u64 {
        self.held
    }

    pub(super) fn check(&self) {
        let done = SPENT.with(|spent| spent.get());
        assert!(done <= self.units, "{done} of {}", self.units);
    }
}

impl Meter for Watched {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion> {
        self.check();
        let done = SPENT.with(|spent| spent.get());
        if done > self.done {
            let step = (done - self.done) as i64;
            let credit = self.credit as i64 - DEFERRED.with(|deferred| deferred.take());
            assert!(self.loose > 0 || step <= credit, "{step} of {credit}");
            (self.done, self.credit) = (done, 0);
        }
        self.credit += units;
        self.units += units;
        Ok(())
    }

    fn hold(&mut self, bytes: u64) -> Result<(), Exhaustion> {
        test_alloc::charge(bytes.saturating_sub(self.held) as i64);
        self.held = self.held.max(bytes);
        if self.loose > 0 {
            self.loose -= 1;
            DEFERRED.with(|deferred| deferred.set(0));
            (self.done, self.credit) = (SPENT.with(|spent| spent.get()), 0);
        }
        Ok(())
    }
}

/// What the pass did for the operations `asked`.
struct Watch {
    found: Vec<Option<Result<Local, Exhaustion>>>,
    /// Most bytes that it reserved.
    held: u64,
    /// Work of the whole pass.
    units: u64,
    counts: Counts,
}

/// Runs the pass over `sample`, and checks that what it did and what it held were paid before.
fn watch(sample: &Sample, asked: &[u32]) -> Watch {
    let solution = Solution::of(sample);
    let Code {
        program,
        solved,
        notes,
        ..
    } = solution.code();
    SPENT.with(|spent| spent.set(0));
    crate::LOOKED.set(0);
    let mut meter = Watched::over(0);
    test_alloc::start();
    let events = events::read(program, solved, notes, &solution.frames, &[], &mut meter).unwrap();
    let code = Code {
        program,
        solved,
        notes,
        events: &events,
        shown: &[],
    };
    let space = Space::of(code, &mut meter).unwrap();
    let classes = classes::classes(code, &space, &mut meter).unwrap();
    let pass = Pass::new(code, &space, &classes, &solution.cleanup, &mut meter).unwrap();
    let frame = Frame::new(code, &space, &pass, 0, &mut meter).unwrap();
    // The definitions of the registers come first and pay for all of their answers at once.
    meter.loose = 2;
    let (found, stopped, counts) = solve::locals(&frame, asked, &mut meter).unwrap();
    assert_eq!(stopped, None);
    let report = test_alloc::stop();
    meter.check();
    // The comparisons of the sorts are paid besides the rest.
    let done = SPENT.with(|spent| spent.get()) + crate::LOOKED.get();
    assert!(done <= meter.units, "{done} of {}", meter.units);
    assert!(
        report.worst_excess <= 0,
        "{} bytes over with {} more, after {} units",
        report.worst_excess,
        report.worst_size,
        meter.units
    );
    Watch {
        found,
        held: meter.held,
        units: meter.units,
        counts,
    }
}

fn every(sample: &Sample) -> Vec<u32> {
    (0..sample.program.ops.len() as u32).collect()
}

/// The four bytes of `value`, as an instruction has them.
fn dword(value: i32) -> String {
    let bytes = value.to_le_bytes();
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// `count` copies from a position to the next one, with a load of the last.
fn chain(count: i32) -> Sample {
    let mut text = format!("55 89e5 81ec{} ", dword(4 * count + 64));
    text += &format!("c785{}05000000 ", dword(-4 * count - 4));
    for at in (1..=count).rev() {
        // mov eax, [ebp-4*at-4], mov [ebp-4*at], eax
        text += &format!("8b85{} 8985{} ", dword(-4 * at - 4), dword(-4 * at));
    }
    text += "8b4dfc";
    blocks(&[&text], &[vec![]])
}

/// What the pass does and holds is paid before, whatever is asked.
#[test]
fn the_definitions_pay_for_their_work_and_bytes() {
    let mut random = Random(0x7a15_c3e8_04bd_926f);
    let mut found = 0;
    for _ in 0..3_000 {
        let sample = random_program(&mut random);
        let all = watch(&sample, &every(&sample)).found;
        found += all.iter().flatten().count();
        // What is asked together does not change an answer.
        let some: Vec<u32> = every(&sample)
            .into_iter()
            .filter(|_| random.coin(3))
            .collect();
        for (&op, one) in some.iter().zip(watch(&sample, &some).found) {
            assert_eq!(one, all[op as usize]);
        }
    }
    assert!(found > 2_000, "{found}");
    // The answers are what weighs in a function with little else.
    let nothing = "90 ".repeat(4_000);
    let others = "8b5de0 ".repeat(4_000);
    let copies = "8b45ec 8945f0 8b45f0 8945f4 8b45f4 8945f8 8b4df8";
    for (text, all, count) in [
        ("8b5df0 ".repeat(4_000), true, 4_000),
        (nothing.clone(), true, 0),
        (nothing + "8b5df0", true, 1),
        // mov [ebp-16], ebx for each, and the search among the values of all of them.
        ("895df0 ".repeat(4_000) + "8b4df0", true, 1),
        // mov eax, [ebp-20] for each, one of which the last load leads to.
        ("8b45ec ".repeat(4_000) + "8945f0 8b4df0", true, 4_001),
        // A chain that looks for what else the function reads.
        (others + copies, false, 1),
    ] {
        let sample = blocks(&[&format!("FRAME {text}")], &[vec![]]);
        let mut asked = every(&sample);
        if !all {
            asked.drain(..asked.len() - 1);
        }
        let found = watch(&sample, &asked).found;
        assert_eq!(found.iter().flatten().count(), count);
    }
    // Answers with no name to pay for, after one write too many.
    let mut texts = vec!["FRAME".to_string()];
    let mut edges = vec![(1..=5).map(|to| (to, false)).collect::<Vec<_>>()];
    for value in 1..=5 {
        texts.push(format!("c745f0{value:02x}000000"));
        edges.push(vec![(6, false)]);
    }
    texts.push("8b5df0 ".repeat(4_000));
    edges.push(vec![]);
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    let sample = blocks(&texts, &edges);
    let found = watch(&sample, &every(&sample)).found;
    let unknown = |one: &Local| one.sites.is_unknown() && one.leaves.unwrap().is_unknown();
    let found = found.iter().flatten();
    assert_eq!(found.filter(|one| unknown(&one.unwrap())).count(), 4_000);
}

/// `count` diamonds. Each of the four branches loads five registers from one position, and the
/// join stores each one in one of `own` positions and loads it back. The loads of the joins are
/// what is asked.
fn diamonds(count: u32, own: u32) -> (Sample, Vec<u32>) {
    // EBX, ECX, EDX, ESI and EDI, with `[ebp+disp32]`.
    const REGS: [&str; 5] = ["9d", "8d", "95", "b5", "bd"];
    let branch: String = REGS
        .iter()
        .map(|reg| format!("8b{reg}{} ", dword(-256)))
        .collect();
    let (mut texts, mut edges, mut asked) = (Vec::new(), Vec::new(), Vec::new());
    let mut ops = 0;
    let mut block = |text: String, next: Vec<u32>, ops: &mut u32| {
        *ops += text.split_whitespace().count() as u32;
        texts.push(text);
        edges.push(next.into_iter().map(|to| (to, false)).collect::<Vec<_>>());
    };
    block("55 89e5 81ec00020000".into(), vec![1], &mut ops);
    for at in 0..count {
        let head = 1 + 6 * at;
        block("90".into(), (1..=4).map(|to| head + to).collect(), &mut ops);
        for _ in 0..4 {
            block(branch.clone(), vec![head + 5], &mut ops);
        }
        let mut join = String::new();
        for (n, reg) in (0..).zip(REGS) {
            let place = dword(-4 * (1 + (n % own)) as i32);
            join += &format!("89{reg}{place} 8b{reg}{place} ");
            asked.push(ops + 2 * n + 1);
        }
        let next = (at + 1 < count).then_some(head + 6);
        block(join, next.into_iter().collect(), &mut ops);
    }
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    (blocks(&texts, &edges), asked)
}

/// What waits for a position gets a node and an edge for each load once the position is solved,
/// and that is reserved before.
#[test]
fn the_loads_that_wait_are_reserved_before_they_go_on() {
    let held = |count| {
        let (sample, asked) = diamonds(count, 5);
        let seen = watch(&sample, &asked);
        assert_eq!(seen.found.iter().flatten().count(), 5 * count as usize);
        assert_eq!(seen.counts.positions, 6);
        // Each load asked leads to one in each of the four branches.
        assert_eq!(seen.counts.loads, 25 * u64::from(count));
        seen.held
    };
    let [once, twice] = [100, 200].map(held);
    assert!(twice <= 5 * once / 2, "{once} {twice}");
}

/// The lists of the search weigh more than the loads when each one waits for sixteen, and also
/// when these are asked too and none waits.
#[test]
fn the_lists_of_the_search_are_reserved_before_they_grow() {
    let [first, second] = [-256, -4].map(dword);
    for count in [1_000, 2_500] {
        // Four loads of the first position in EBX, four stores of it in the second one, and
        // `count` loads of that, each with sixteen ways to the first.
        let mut texts = vec!["55 89e5 81ec00020000".to_string()];
        texts.resize(5, format!("8b9d{first}"));
        texts.push("90".into());
        texts.resize(10, format!("899d{second}"));
        texts.push(format!("8b8d{second} ").repeat(count));
        let four = |from: u32| (from..from + 4).map(|to| (to, false)).collect::<Vec<_>>();
        let mut edges = vec![four(1)];
        edges.resize(5, vec![(5, false)]);
        edges.push(four(6));
        edges.resize(10, vec![(10, false)]);
        edges.push(vec![]);
        let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
        let sample = blocks(&texts, &edges);
        let all = every(&sample);
        for asked in [&all[..], &all[all.len() - count..]] {
            let seen = watch(&sample, asked);
            assert_eq!(seen.counts.loads, count as u64 + 4);
            let last = seen.found[asked.len() - 1].unwrap().unwrap();
            assert_eq!(last.sites.iter().count(), 4);
        }
    }
}

/// The lists of the pass are sorted in bytes reserved before, when each one is long and in no
/// order.
#[test]
fn the_sorts_of_long_lists_are_reserved_before() {
    const COUNT: i32 = 400;
    // Each position of a first half goes to one of the second half, and then all of those are
    // read, in three other orders.
    let place = |at: i32, step: i32| dword(-4 * (1 + at * step % COUNT));
    let moved = |at: i32, step: i32| dword(-4 * (1 + COUNT + at * step % COUNT));
    let mut text = format!("55 89e5 81ec{} ", dword(8 * COUNT + 64));
    for at in 0..COUNT {
        text += &format!("8b85{} 8985{} ", place(at, 153), moved(at, 207));
    }
    for at in 0..COUNT {
        text += &format!("8b8d{} ", moved(at, 171));
    }
    let sample = blocks(&[&text], &[vec![]]);
    let all = every(&sample);
    let last = &all[all.len() - COUNT as usize..];
    for asked in [last, &all] {
        let seen = watch(&sample, asked);
        assert!(seen.found.iter().flatten().count() >= COUNT as usize);
        assert_eq!(seen.counts.positions, 2 * COUNT as u64);
    }
}

/// So is the list of what else a long function reads, for a load that goes on through a few places.
#[test]
fn the_sort_of_what_is_left_is_reserved_before() {
    const COUNT: i32 = 2000;
    const PLACES: i32 = 40;
    const LINKS: i32 = 6;
    let place = |at: i32| dword(-4 * (1 + at));
    let mut text = format!("55 89e5 81ec{} ", dword(4 * (PLACES + LINKS) + 64));
    for at in 0..COUNT {
        text += &format!("8b8d{} ", place(LINKS + 1 + at * 7 % PLACES));
    }
    for at in 0..LINKS {
        text += &format!("8b85{} 8985{} ", place(at), place(at + 1));
    }
    text += &format!("8b85{} ", place(LINKS));
    let sample = blocks(&[&text], &[vec![]]);
    let all = every(&sample);
    let seen = watch(&sample, &all[all.len() - 1..]);
    assert!(seen.counts.positions > LINKS as u64);
}

/// The visits of the blocks pay for each position that changes at their entry.
#[test]
fn the_visits_are_paid_for_each_position() {
    // mov [ebp-4*at], eax and mov ecx, [ebp-4*at], and then blocks with nothing but a jump.
    let first: String = (1..=BATCH as i32)
        .map(|at| format!("8985{0} 8b8d{0} ", dword(-4 * at)))
        .collect();
    let mut texts = vec![format!("55 89e5 81ec00020000 {first}")];
    texts.extend((0..400).map(|_| "eb00".into()));
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    let last = texts.len() as u32 - 1;
    let edges: Vec<_> = (0..=last)
        .map(|at| (at + 1..=last.min(at + 1)).map(|to| (to, false)).collect())
        .collect();
    let sample = blocks(&texts, &edges);
    let counts = watch(&sample, &every(&sample)).counts;
    assert_eq!((counts.batches, counts.positions), (1, BATCH as u64));
}

/// Every walk over the exits searches the positions, and pays for it.
#[test]
fn the_exits_are_paid_at_each_walk() {
    let work = |count: usize| {
        // Many positions, and lea eax, [ebp-64]; mov [ebx], eax.
        let reads: String = (1..=BATCH as i32)
            .map(|at| format!("8b8d{} ", dword(-4 * at)))
            .collect();
        let exits = "8d45c0 8903 ".repeat(count);
        let sample = blocks(&[&format!("FRAME {reads} {exits}")], &[vec![]]);
        watch(&sample, &every(&sample)).units
    };
    let [once, twice, four] = [400, 800, 1600].map(work);
    assert!((four - twice) * 10 <= (twice - once) * 23);
}

/// The batches of a chain grow, so its copies share the walks and the short ones solve little
/// that nothing asked.
#[test]
fn a_chain_is_solved_in_growing_batches() {
    let run = |count: i32| {
        let sample = chain(count);
        let ops = sample.program.ops.len() as u64;
        let seen = watch(&sample, &[ops as u32 - 1]);
        let last = seen.found[0].unwrap().unwrap();
        let leaf = last.leaves.unwrap().single().unwrap();
        assert!(matches!(
            leaf,
            Leaf::Local(LocalSite::Stored(_, Constant(5)))
        ));
        // The end of the chain is the end of every part of it.
        let all = watch(&sample, &every(&sample)).found;
        assert!(all.iter().flatten().all(|one| {
            let leaves = one.unwrap().leaves.unwrap();
            leaves.single() == Some(leaf)
        }));
        let positions = count as u64 + 1;
        assert_eq!(seen.counts.positions, positions);
        assert!(seen.counts.batches <= 7 + positions.div_ceil(BATCH as u64));
        assert!(seen.units < local_ceiling(ops), "{count}: {}", seen.units);
        (seen.counts.batches, seen.units)
    };
    // One for what is asked, then up to 1, 2, 4, 8, 16, 32 and 64.
    for (count, batches) in [(0, 1), (1, 2), (3, 3), (4, 4), (63, 7), (64, 8), (128, 9)] {
        assert_eq!(run(count).0, batches, "{count}");
    }
    // Twice the function and twice the full batches.
    let [(_, one), (_, two)] = [511, 1023].map(run);
    assert!(two <= one * 9 / 2, "{one} {two}");
}

/// The first batch has what is asked and the second what the first chains need, however much the
/// function reads.
#[test]
fn a_short_chain_solves_no_position_that_it_does_not_need() {
    // mov [ebp-4*at], eax and mov ecx, [ebp-4*at]
    let others: String = (3..51)
        .map(|at| format!("8985{0} 8b8d{0} ", dword(-4 * at)))
        .collect();
    let copy = "8b45f8 8945fc";
    for (text, positions) in [("8b4df8", 1), ("8b4dfc", 2)] {
        // sub esp, 256
        let text = format!("55 89e5 81ec00010000 8945f8 {others} {copy} {text}");
        let sample = blocks(&[&text], &[vec![]]);
        let last = sample.program.ops.len() as u32 - 1;
        let counts = watch(&sample, &[last]).counts;
        assert_eq!((counts.batches, counts.positions), (positions, positions));
    }
}

/// A store that runs only after a call that may not return gives its leaves the same doubt, also
/// where the load runs without the call.
#[test]
fn a_leaf_past_a_call_that_may_not_return_says_so() {
    let edges = [
        vec![(1, false), (2, false)],
        vec![(3, false)],
        vec![(3, false)],
        vec![],
    ];
    let texts = ["FRAME", "lost 895df0", "895df0", "8b4df0"];
    let local = last(&blocks(&texts, &edges));
    assert!(!local.sites.rest.needs_return);
    assert!(local.leaves.unwrap().rest.needs_return);
    // And the load itself after the call.
    let local = last(&blocks(&["FRAME lost 895df0 8b4df0"], &[vec![]]));
    assert!(local.sites.rest.needs_return);
}

/// A register with more definitions than a list has hides every leaf, the known ones too.
#[test]
fn a_store_of_a_register_with_too_many_definitions_hides_the_leaves() {
    let mut texts = vec!["FRAME".to_string()];
    let mut edges = vec![(1..=6).map(|to| (to, false)).collect::<Vec<_>>()];
    for value in 1..=5 {
        texts.push(format!("bb{value:02x}000000")); // mov ebx, value
        edges.push(vec![(7, false)]);
    }
    texts.extend(["c745f005000000", "895df0", "8b4df0"].map(String::from));
    edges.extend([vec![(8, false)], vec![(8, false)], vec![]]);
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    let local = last(&blocks(&texts, &edges));
    assert_eq!(local.sites.iter().count(), 2);
    assert!(local.leaves.unwrap().is_unknown());
}

/// Stops the pass at a quota, and keeps each sum that it was asked for. It takes nothing more after
/// it refuses something.
struct Cut {
    units: u64,
    bytes: u64,
    used: u64,
    sums: Vec<u64>,
    holds: Vec<u64>,
    refused: bool,
}

impl Cut {
    fn at(units: u64, bytes: u64) -> Self {
        Cut {
            units,
            bytes,
            used: 0,
            sums: Vec::new(),
            holds: Vec::new(),
            refused: false,
        }
    }

    fn fits(&mut self, fits: bool, resource: CfgResource) -> Result<(), Exhaustion> {
        assert!(!self.refused, "asked again after a refusal");
        self.refused = !fits;
        match fits {
            true => Ok(()),
            false => Err(Exhaustion::Cfg(resource)),
        }
    }
}

impl Meter for Cut {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion> {
        self.used += units;
        self.sums.push(self.used);
        self.fits(self.used <= self.units, CfgResource::FlowWork)
    }

    fn hold(&mut self, bytes: u64) -> Result<(), Exhaustion> {
        self.holds.push(bytes);
        self.fits(bytes <= self.bytes, CfgResource::TempMemory)
    }
}

/// The pass ends at the first refusal, so how many answers and how many leaves there are changes
/// only where a payment or a reservation starts to fit, and every quota from zero gives what one of
/// those here gives.
#[test]
fn a_greater_quota_never_gives_fewer_answers() {
    let copies = |count: i32| {
        // mov ecx, [ebp-4*at] and mov [ebp-4*at], ecx.
        let copy = |at| format!("8b8d{0} 898d{0} ", dword(-4 * at));
        let copies: String = (1..=count).map(copy).collect();
        let sample = blocks(&[&format!("55 89e5 81ec00040000 {copies}")], &[vec![]]);
        let all = every(&sample);
        (sample, all, count as usize)
    };
    // Of the last one only the load is asked, and the leaves need batches of their own.
    let long = chain(70);
    let last = every(&long).split_off(long.program.ops.len() - 1);
    for (sample, asked, count) in [copies(70), copies(130), (long, last, 1)] {
        let solution = Solution::of(&sample);
        let code = solution.code();
        let free = &mut Unmetered;
        let space = Space::of(code, free).unwrap();
        let classes = classes::classes(code, &space, free).unwrap();
        let pass = Pass::new(code, &space, &classes, &solution.cleanup, free).unwrap();
        let frame = Frame::new(code, &space, &pass, 0, free).unwrap();
        let ready = |meter: &mut Cut| match solve::locals(&frame, &asked, meter) {
            Err(_) => (0, 0),
            Ok((found, stopped, _)) => {
                let found = found.iter().flatten().flatten();
                let leaves = found.clone().filter(|one| one.leaves.is_ok()).count();
                let found = found.count();
                assert_eq!(stopped.is_none(), leaves == count);
                (found, leaves)
            }
        };
        let mut whole = Cut::at(u64::MAX, u64::MAX);
        let all = (count, count);
        assert_eq!(ready(&mut whole), all);
        let mut seen = Vec::new();
        for (quotas, by_units) in [(whole.sums, true), (whole.holds, false)] {
            let mut quotas: Vec<u64> = quotas.iter().flat_map(|&sum| [sum - 1, sum]).collect();
            quotas.push(0);
            quotas.sort_unstable();
            quotas.dedup();
            let mut last = (0, 0);
            for quota in quotas {
                let now = ready(&mut match by_units {
                    true => Cut::at(quota, u64::MAX),
                    false => Cut::at(u64::MAX, quota),
                });
                assert!(
                    now.0 >= last.0 && now.1 >= last.1,
                    "{last:?}, {now:?} with {quota}"
                );
                last = now;
                if by_units {
                    seen.push(now.0);
                }
            }
            assert_eq!(last, all);
        }
        // Each batch gives its own.
        seen.dedup();
        let batches = (1..)
            .map(|batch| batch * BATCH)
            .take_while(|&one| one < count);
        let steps: Vec<usize> = [0].into_iter().chain(batches).chain([count]).collect();
        assert_eq!(seen, steps);
    }
}
