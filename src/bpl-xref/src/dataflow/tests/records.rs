//! What the search of the exception records finds in small programs.

use super::exposure::blocks;
use super::frame::Paid;
use crate::cfg::{CfgResource, search_work};
use crate::dataflow::domain::{EAX, EBP, ECX, ESP};
use crate::dataflow::left::{Left, Put, Received, Write};
use crate::dataflow::records::record_ceiling;
use crate::dataflow::records::{self, Found};
use crate::dataflow::solve::{self, Meter, Unmetered, VisitOrder};
use crate::dataflow::state::SPENT;
use crate::dataflow::transfer::Op;
use crate::dataflow::{Hypothesis, HypothesisSet, MOST_LEFT, Sets, StackDelta};
use crate::locate::Exhaustion;

/// `mov dword ptr [esp+4], 0`, over the handler of a record at ESP.
const OVER: &str = "c744240400000000";
/// `mov ecx, fs:[0]` and `mov dword ptr [ecx+4], 0`.
const OVER_THE_FIRST: &str = "648b0d00000000 c7410400000000";

/// The work of the search over a function that opens a record and goes on with `text`, and the number
/// of its positions.
fn work(text: &str) -> (u64, usize) {
    let edges = [vec![(1, false), (2, true)], vec![], vec![]];
    let program = blocks(&["FRAME OPEN", text, "90"], &edges).program;
    let mut sets = Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
    let mut paid = Paid::default();
    SPENT.with(|spent| spent.set(0));
    records::search(&program, None, &fixpoint, &sets, &mut paid).unwrap();
    (paid.units, fixpoint.keys.len())
}

/// What the write rests on when a function whose blocks are `parts`, one after the other, replaces
/// the handler of a record. Each one with `OPEN`, which ends it, has a block with `handler` of its
/// own.
fn replaces(parts: &[&str], handler: &str) -> Option<HypothesisSet> {
    found(parts, handler, Left::NOTHING).unwrap().handler
}

/// What is found when every callee leaves `left`.
pub(super) fn found(parts: &[&str], handler: &str, left: Left) -> Result<Found, Exhaustion> {
    let (last, mut texts) = (parts.len(), parts.to_vec());
    let mut edges = vec![Vec::new(); last];
    for (at, part) in parts.iter().enumerate() {
        if at + 1 != last {
            edges[at].push((at as u32 + 1, false));
        }
        if part.ends_with("OPEN") {
            edges[at].push((texts.len() as u32, true));
            texts.push(handler);
        }
    }
    edges.resize(texts.len(), Vec::new());
    found_within(&texts, &edges, left)
}

/// The same in the blocks `texts`, with the ways of `edges`, and with the work that a function of
/// their size may take. A search that does not end is refused.
pub(super) fn found_within(
    texts: &[&str],
    edges: &[Vec<(u32, bool)>],
    left: Left,
) -> Result<Found, Exhaustion> {
    let ops = blocks(texts, edges).program.ops.len() as u64;
    let mut paid = Paid {
        ceiling: Some(record_ceiling(ops)),
        ..Paid::default()
    };
    found_in(texts, edges, left, &mut paid)
}

/// The same, paid to `meter`.
pub(super) fn found_in(
    texts: &[&str],
    edges: &[Vec<(u32, bool)>],
    left: Left,
    meter: &mut dyn Meter,
) -> Result<Found, Exhaustion> {
    let mut program = blocks(texts, edges).program;
    for summary in &mut program.summaries {
        summary.left = left;
    }
    for (block, text) in program.blocks.iter_mut().zip(texts) {
        // ret, and jmp eax
        block.is_finally_end = block.succs != 0 && (text.ends_with("c3") || text.ends_with("ffe0"));
    }
    let blocks = program.blocks.iter_mut().zip(texts);
    for (block, _) in blocks.filter(|(_, text)| text.ends_with("OPEN")) {
        // `push ebp`, the second of the five that open the record.
        block.saves_ebp = Some(block.first_op + block.ops - 4);
    }
    let mut sets = Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
    SPENT.with(|spent| spent.set(0));
    records::search(&program, None, &fixpoint, &sets, meter)
}

/// The units and the work of the search over a function that goes to one of `records` blocks, which
/// open a record each and all go on with `text`. Every callee leaves `left`, and nothing is found.
fn joined(records: usize, text: &str, left: Left) -> (u64, u64) {
    let mut paid = Paid::default();
    join(records, text, left, &mut paid);
    (paid.units, SPENT.with(|spent| spent.get()))
}

/// The search of [`joined`], paid to `meter`.
fn join(records: usize, text: &str, left: Left, meter: &mut dyn Meter) {
    let body = records as u32 + 1;
    let mut texts = vec!["FRAME"];
    texts.extend(vec!["OPEN"; records]);
    texts.push(text);
    texts.extend(vec!["90"; records]);
    let mut edges = vec![(1..body).map(|to| (to, false)).collect::<Vec<_>>()];
    edges.extend((1..body).map(|at| vec![(body, false), (body + at, true)]));
    edges.resize(texts.len(), Vec::new());
    let found = found_in(&texts, &edges, left, meter).unwrap();
    assert!(found.handler.is_none() && found.frames.is_empty());
}

/// Each payment, with the work done before it.
#[derive(Default)]
struct Log(Vec<(u64, u64)>);

impl Meter for Log {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion> {
        self.0.push((units, SPENT.with(|spent| spent.get())));
        Ok(())
    }
}

/// A write over a record pays for the search of what was there, before the search.
#[test]
fn a_write_over_a_record_pays_for_its_positions() {
    // mov dword ptr [ebp-4], 0, past the record, and mov dword ptr [esp-4], 0, for which the block is
    // read in both
    let of = |write: &str| work(&format!("{write} c74424fc00000000"));
    let ((over, keys), (past, others)) = (of(OVER), of("c745fc00000000"));
    assert_eq!(keys, others);
    assert_eq!(over - past, 2 * search_work(keys));
    let program = blocks(
        &["FRAME OPEN", OVER, "90"],
        &[vec![(1, false), (2, true)], vec![], vec![]],
    )
    .program;
    let mut sets = Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
    let mut log = Log::default();
    records::search(&program, None, &fixpoint, &sets, &mut log).unwrap();
    let search = 2 * search_work(fixpoint.keys.len());
    let paid = |pair: &[(u64, u64)]| pair[0].0 == search && pair[1].1 == pair[0].1 + search;
    assert!(log.0.windows(2).any(paid), "{search} {:?}", log.0);
}

/// The lots are looked at one at a time, so the memory of the search follows the function and not the
/// number of its records times that of its blocks.
#[test]
fn the_memory_of_the_search_is_linear() {
    let held = |count: usize| {
        let mut texts = vec!["FRAME"];
        let mut edges = vec![vec![(1, false)]];
        for at in 0..count as u32 {
            texts.extend(["OPEN", "CLOSE"]);
            let handler = 1 + 2 * count as u32 + at;
            edges.push(vec![(2 * at + 2, false), (handler, true)]);
            edges.push(vec![(2 * at + 3, false)]);
        }
        *edges.last_mut().unwrap() = Vec::new();
        texts.extend(vec!["90"; count]);
        edges.resize(texts.len(), Vec::new());
        let program = blocks(&texts, &edges).program;
        let mut sets = Sets::default();
        let order = VisitOrder::ReversePostorder;
        let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
        SPENT.with(|spent| spent.set(0));
        let mut paid = Paid::default();
        records::search(&program, None, &fixpoint, &sets, &mut paid).unwrap();
        paid.held
    };
    let (one, four) = (held(64), held(256));
    assert!(four <= 4 * one, "{one} {four}");
}

#[test]
fn a_write_replaces_the_handler_of_a_record_that_is_linked() {
    let of = |parts: &[&str]| replaces(parts, "90").is_some();
    assert!(of(&["FRAME OPEN", OVER]));
    assert!(of(&["FRAME OPEN", OVER_THE_FIRST]));
    // lea edi, [esp+4]; mov ecx, 1; rep stosd
    assert!(of(&["FRAME OPEN", "8d7c2404 b901000000 f3ab"]));
    // The inner one is closed, and the outer one is still there.
    assert!(of(&["FRAME OPEN", "OPEN", &format!("CLOSE {OVER}")]));
    // mov dword ptr [esp], 0, over the link, which goes to another record of the function or of a
    // caller
    let link = "c7042400000000";
    assert!(of(&["FRAME OPEN", "OPEN", link]));
    assert!(of(&["FRAME OPEN", link]));
    assert!(!of(&["FRAME OPEN", &format!("CLOSE {link}")]));
    // mov dword ptr [esp-8], 0, where the handler was
    assert!(!of(&["FRAME OPEN", "CLOSE c74424f800000000"]));
    // The RTL takes the record out before the handler runs.
    assert!(replaces(&["FRAME OPEN", "90"], OVER_THE_FIRST).is_none());
}

/// A write whose address rests on a hypothesis counts as any other, and says what it rests on.
#[test]
fn a_write_says_what_its_address_rests_on() {
    let of = |parts: &[&str]| replaces(parts, "90");
    let abi = Some(HypothesisSet::of(Hypothesis::AbiAssumed));
    let nothing = Some(HypothesisSet::EMPTY);
    // The record is opened after a call that may leave ESP at another place.
    assert_eq!(of(&["FRAME guessed OPEN", OVER]), abi);
    // mov dword ptr [ebx+4], 0, by lea ebx, [esp] before a call that may change EBX
    let by_ebx = "c7430400000000";
    let after = format!("8d1c24 known {by_ebx}");
    assert_eq!(of(&["FRAME OPEN", &after, "CLOSE"]), abi);
    // The same by lea ebx, [esp] and by lea ebx, [esp+12], with the record after the call, where the
    // 12 bytes below ESP were.
    let certain = |lea: &str| format!("FRAME 83ec0c {lea} known 83c40c OPEN");
    assert_eq!(of(&[&certain("8d1c24"), by_ebx, "CLOSE"]), abi);
    assert_eq!(of(&[&certain("8d5c240c"), by_ebx, "CLOSE"]), None);
    // mov ebx, number; mov [esp+4], ebx, with the number of the handler
    let same = |before: &str| of(&[&format!("FRAME bb00404000 {before} OPEN"), "895c2404"]);
    assert_eq!(same(""), None);
    assert_eq!(same("known"), nothing);
    // mov ebx, 2; mov ecx, ebx; lea edi, [esp]; rep stosd, with a count that is not certain
    let times = |between: &str| format!("bb02000000 {between} 89d9 8d3c24 f3ab");
    assert_eq!(of(&["FRAME OPEN", &times("")]), nothing);
    assert_eq!(of(&["FRAME OPEN", &times("known")]), nothing);
    // and esi, 1; mov [esp+4*esi], eax, and the same with a call between them that may change ESI
    assert_eq!(of(&["FRAME OPEN", "83e601 8904b4"]), nothing);
    assert_eq!(of(&["FRAME OPEN", "83e601 known 8904b4"]), abi);
    // mov esi, 1; mov [esp+4*esi], eax, with the call between them, or before the record
    let index = "be01000000";
    let write = |between: &str| format!("{index} {between} 8904b4");
    assert_eq!(of(&["FRAME OPEN", &write("")]), nothing);
    assert_eq!(of(&["FRAME OPEN", &write("known")]), abi);
    // and esi, 1; lea ecx, [esp+8]; sub ecx, esi; mov [ecx], eax, with the call after the first
    let less = |between: &str| format!("83e601 {between} 8d4c2408 29f1 8901");
    assert_eq!(of(&["FRAME OPEN", &less("")]), nothing);
    assert_eq!(of(&["FRAME OPEN", &less("known")]), abi);
    // lea ebx, [ebp-20]; the call; lea ecx, [ebp-36]; mov [ebp+4*esi-20], ecx; mov ecx, [ebx];
    // mov [ecx], eax, with and esi, 0 or 1, and the same by EBP after the call
    let kept = |load: &str| {
        let write = "8d5dec known 83e601 8d4ddc 894cb5ec";
        format!("{write} {load} 8901")
    };
    assert_eq!(of(&["FRAME OPEN", &kept("8b0b")]), abi);
    let before = format!("FRAME {index} known OPEN");
    assert_eq!(of(&[&before, "8904b4"]), abi);
    // The first write rests on nothing.
    let both = format!("8d1c24 {OVER} known {by_ebx}");
    assert_eq!(of(&["FRAME OPEN", &both, "CLOSE"]), nothing);
}

/// The EBP of the record put back under a hypothesis that the record does not have may be another.
#[test]
fn the_same_frame_under_a_hypothesis_is_another() {
    let frames = |text: &str| {
        let found = found(&["FRAME OPEN", text, "CLOSE"], "90", Left::NOTHING);
        found.unwrap().frames.len()
    };
    // mov [esp+8], ebp
    assert_eq!(frames("896c2408"), 0);
    // The record has the EBP that a call before it may have changed, and so has the write.
    let after = found(
        &["FRAME known OPEN", "896c2408", "CLOSE"],
        "90",
        Left::NOTHING,
    );
    assert_eq!(after.unwrap().frames.len(), 0);
    // mov ebx, ebp; mov [esp+8], ebx, and the same with a call between them that may change EBX
    assert_eq!(frames("89eb 895c2408"), 0);
    assert_eq!(frames("89eb known 895c2408"), 1);
}

/// What the write rests on when the constructor whose blocks are `texts` replaces the handler of a
/// record. Its call `links` links one, and every callee writes over the handler past its return address
/// and the link.
fn replaces_in_a_constructor(texts: &[&str], edges: &[Vec<(u32, bool)>]) -> Option<HypothesisSet> {
    let mut program = blocks(texts, edges).program;
    let value = Some(Put::Number(1));
    for summary in &mut program.summaries {
        summary.left = Left::of(
            Received::Register(ESP),
            &[Write {
                disp: 8,
                size: 4,
                value,
                ..Write::default()
            }],
            false,
        );
    }
    let links = |op: &Op| match *op {
        Op::Call { summary } => program.summaries[summary as usize].stack == StackDelta::LinksFrame,
        _ => false,
    };
    let call = program.ops.iter().position(links).unwrap() as u32;
    let mut sets = Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
    let found = records::search(&program, Some(call), &fixpoint, &sets, &mut Unmetered);
    found.unwrap().handler
}

/// The exit of a `try` that gives the body another EBP counts in a function that reads `fs:[0]` too.
#[test]
fn an_exit_with_another_ebp_counts_after_a_read_of_the_first_record() {
    let frames = |part: &str| {
        let found = found(&["FRAME OPEN", part, "90"], "90", Left::NOTHING);
        found.unwrap().frames.len()
    };
    // lea ebp, [ebp-4] and the call, and the same after mov ecx, fs:[0]
    assert_eq!(frames("8d6dfc nested"), 1);
    assert_eq!(frames("648b0d00000000 8d6dfc nested"), 1);
    assert_eq!(frames("648b0d00000000 nested"), 0);
}

/// The dataflow has no position where ESP is not known, after the call that links the record of a
/// constructor, so what the write rests on is what the place of that record does.
#[test]
fn a_write_in_a_constructor_rests_on_the_place_of_its_record() {
    let of = |before: &str, after: &str| {
        replaces_in_a_constructor(&[&format!("{before} links {after}")], &[vec![]])
    };
    let abi = HypothesisSet::of(Hypothesis::AbiAssumed);
    for after in [OVER, "known"] {
        assert_eq!(of("FRAME", after), Some(HypothesisSet::EMPTY));
        assert_eq!(of("FRAME guessed", after), Some(abi));
    }
}

/// The block that calls what links the record of a constructor may also open one, and has both.
#[test]
fn a_block_may_link_the_record_of_a_constructor_and_another() {
    let of = |text: &str| {
        replaces_in_a_constructor(
            &[text, "90", "90"],
            &[vec![(1, false), (2, true)], vec![], vec![]],
        )
    };
    assert_eq!(of("FRAME links known OPEN"), Some(HypothesisSet::EMPTY));
    assert_eq!(of("FRAME known links OPEN"), None);
}

/// On one of the paths `fs:[0]` has the inner record, and on the other the outer one.
#[test]
fn a_callee_writes_over_every_record_that_may_be_the_one_of_the_thread() {
    // push ebp; push 0; push 0
    let texts = ["FRAME OPEN", "OPEN", "55 6a00 6a00", "known", "90", "90"];
    let edges = [
        vec![(1, false), (2, false), (4, true)],
        vec![(3, false), (5, true)],
        vec![(3, false)],
        vec![],
        vec![],
        vec![],
    ];
    let of = |disp, value| {
        let left = Left::of(
            Received::Record,
            &[Write {
                disp,
                size: 4,
                value,
                ..Write::default()
            }],
            false,
        );
        let found = found_within(&texts, &edges, left).unwrap();
        (found.handler.is_some(), found.frames.len())
    };
    for value in [None, Some(Put::Number(1))] {
        assert_eq!(of(0, value), (true, 0));
        assert_eq!(of(4, value), (true, 0));
        assert_eq!(of(8, value), (false, 2));
        assert_eq!(of(-4, value), (false, 0));
    }
}

/// Each place that a callee writes by the record of `fs:[0]`, which is one of many, is looked at once
/// in each of them, and that is paid for.
#[test]
fn a_callee_that_writes_by_one_of_many_records_pays_for_each() {
    let of = |records: usize, count: usize| {
        let writes: Vec<_> = (0..count as i32)
            .map(|at| Write {
                disp: 12 + 4 * at,
                size: 4,
                value: Some(Put::Number(1)),
                ..Write::default()
            })
            .collect();
        let left = Left::of(Received::Record, &writes, false);
        joined(records, "known", left)
    };
    for records in [2, 8, 32] {
        let (few, many) = (of(records, 4), of(records, 32));
        let more = 28 * records as u64;
        assert_eq!(many.1 - few.1, more, "{records}");
        // A write pays for one more than its looks at the records, and its place for one in each.
        assert_eq!(many.0 - few.0, 2 * more + 28, "{records}");
    }
}

/// `xor eax, eax; mov fs:[eax], edx`, for which a block is read, and `count` times `text`.
fn after_a_write(text: &str, count: usize) -> String {
    format!("31c0 648910 {}", text.repeat(count))
}

/// Each write to `fs:[0]` looks once at the records that are linked there, and pays one unit for
/// each. Any other operation costs the same whatever the records are.
#[test]
fn a_write_to_the_first_record_pays_for_the_linked_ones() {
    for records in [2, 8, 32] {
        // mov fs:[eax], edx; and mov ecx, edx
        let [first, other] = ["648910 ", "8bca "].map(|text| {
            let of = |count| joined(records, &after_a_write(text, count), Left::NOTHING);
            let (few, many) = (of(50), of(200));
            (many.0 - few.0, many.1 - few.1)
        });
        assert!(first.1 >= 150 * records as u64, "{records}");
        assert_eq!(other.1, 0, "{records}");
        assert_eq!(first.0 - other.0, first.1, "{records}");
    }
}

/// The looks of a write to `fs:[0]` are paid for before them.
#[test]
fn a_write_to_the_first_record_pays_before() {
    let (records, count) = (7, 50);
    let mut log = Log::default();
    let text = after_a_write("648910 ", count);
    join(records, &text, Left::NOTHING, &mut log);
    // The block is read once with all the records linked.
    let looks = records as u64;
    let paid = |pair: &&[(u64, u64)]| pair[0].0 == looks && pair[1].1 == pair[0].1 + looks;
    assert_eq!(log.0.windows(2).filter(paid).count(), count + 1);
}

/// Each write of a callee is looked at against every record, and what it received is looked for.
#[test]
fn the_costs_of_what_a_callee_leaves_over_a_record() {
    // lea eax, [esp]
    let texts = ["FRAME OPEN", "8d0424 known", "90"];
    let edges = [vec![(1, false), (2, true)], vec![], vec![]];
    let received = Received::Register(EBP);
    let costs = [
        (Received::Record, Put::Number(1)),
        (Received::Register(EAX), Put::Number(1)),
        (Received::Register(EAX), Put::Received(received, 0)),
        (
            Received::Register(EAX),
            Put::Received(Received::Argument(4), 0),
        ),
    ]
    .map(|(base, value)| {
        let value = Some(value);
        let writes = [40, 44, 48].map(|disp| Write {
            disp,
            size: 4,
            value,
            ..Write::default()
        });
        [0, 1, 3].map(|count| {
            let left = Left::of(base, &writes[..count], false);
            let mut paid = Paid::default();
            found_in(&texts, &edges, left, &mut paid).unwrap();
            paid.units
        })
    });
    assert_eq!(
        costs,
        [[26, 92, 96], [26, 93, 113], [26, 103, 143], [26, 108, 162]]
    );
}

/// A callee writes over a record by the address that it receives, by its own ESP or by `fs:[0]`.
#[test]
fn a_callee_replaces_the_handler_and_the_frame() {
    let of = |parts: &[&str], base, disp, value| {
        let left = Left::of(
            base,
            &[Write {
                disp,
                size: 4,
                value,
                ..Write::default()
            }],
            false,
        );
        let found = found(parts, "90", left).unwrap();
        (found.handler.is_some(), found.frames.len())
    };
    let (another, one_of_some) = (Some(Put::Number(0x40_3000)), None);
    let linked = ["FRAME OPEN", "8d0424 known", "CLOSE"];
    for value in [another, one_of_some] {
        // The return address is between the ESP of the callee and the record.
        for (base, link) in [
            (Received::Register(ESP), 4),
            (Received::Register(EAX), 0),
            (Received::Record, 0),
        ] {
            assert_eq!(of(&linked, base, link - 4, value), (false, 0));
            assert_eq!(of(&linked, base, link, value), (true, 0));
            assert_eq!(of(&linked, base, link + 4, value), (true, 0));
            assert_eq!(of(&linked, base, link + 8, value), (false, 1));
            assert_eq!(of(&linked, base, link + 12, value), (false, 0));
        }
    }
    // The call before the record is linked and the one after it is closed.
    for parts in [
        ["FRAME known OPEN", "90", "CLOSE"],
        ["FRAME OPEN", "90", "CLOSE known"],
    ] {
        assert_eq!(of(&parts, Received::Record, 4, another), (false, 0));
    }
    // The inner one of two is the record of `fs:[0]`.
    let nested = ["FRAME OPEN", "OPEN", "known", "CLOSE"];
    assert_eq!(of(&nested, Received::Record, 8, another), (false, 1));
    assert_eq!(of(&nested, Received::Record, 20, another), (false, 1));
}

/// A callee that puts the same EBP in the record changes nothing, whatever it tells the address by.
#[test]
fn a_callee_that_puts_the_same_frame_back_changes_nothing() {
    // The record is 40 bytes below the EBP of the function.
    let linked = ["FRAME OPEN", "8d0424 known", "CLOSE"];
    let of = |base, link: i32, from, more| {
        let value = Some(Put::Received(from, more));
        let left = Left::of(
            base,
            &[Write {
                disp: link + 8,
                size: 4,
                value,
                ..Write::default()
            }],
            false,
        );
        let found = found(&linked, "90", left).unwrap();
        (found.handler.is_some(), found.frames.len())
    };
    let [ebp, eax, esp] = [EBP, EAX, ESP].map(Received::Register);
    let record = Received::Record;
    for (base, link) in [(esp, 4), (eax, 0), (record, 0)] {
        for (from, same) in [(ebp, 0), (eax, 40), (record, 40), (esp, 44)] {
            assert_eq!(of(base, link, from, same), (false, 0), "{base:?} {from:?}");
            assert_eq!(
                of(base, link, from, same - 8),
                (false, 1),
                "{base:?} {from:?}"
            );
        }
        // ECX has nothing known, and it may be the same.
        assert_eq!(of(base, link, Received::Register(ECX), 0), (false, 1));
    }
}

/// A callee that puts the same EBP in the record on some path, and another on the others, may have
/// changed nothing.
#[test]
fn a_callee_that_may_put_the_same_frame_back_keeps_it() {
    let value = |reg, more| Write {
        disp: 12,
        size: 4,
        value: Some(Put::Received(Received::Register(reg), more)),
        or_other: true,
    };
    let [same, other, third] = [value(EBP, 0), value(ESP, 36), value(ESP, 32)];
    for (all, frames) in [([same, other], 0), ([other, same], 0), ([other, third], 1)] {
        let left = Left::of(Received::Register(ESP), &all, false);
        let found = found(&["FRAME OPEN", "8d0424 known", "CLOSE"], "90", left).unwrap();
        assert_eq!(
            (found.handler.is_some(), found.frames.len()),
            (false, frames)
        );
    }
}

/// The values of a callee part the bytes around them, and the search has room for every part.
#[test]
fn the_search_has_room_for_every_part_of_what_a_callee_leaves() {
    let around = Write {
        disp: -248,
        size: 244,
        ..Write::default()
    };
    let values = (1..MOST_LEFT as i32).map(|at| Write {
        disp: -248 + 8 * (at - 1) + 4,
        size: 4,
        value: Some(Put::Number(1)),
        or_other: false,
    });
    let all: Vec<Write> = [around].into_iter().chain(values).collect();
    let left = Left::of(Received::Register(EBP), &all, false);
    assert!(left.most_parts() > all.len());
    let known = ["known"; 8].join(" ");
    let found = found(&["FRAME OPEN", &known, "CLOSE"], "90", left).unwrap();
    assert!(found.handler.is_some());
}

/// A summary that a ceiling cut may leave out a write over the record, so the search gives no
/// answer. Where no record is linked, it says nothing of one.
#[test]
fn a_callee_that_leaves_more_than_it_says_ends_the_search() {
    let left = Left::of(
        Received::Record,
        &[Write {
            disp: 40,
            size: 4,
            value: Some(Put::Number(1)),
            ..Write::default()
        }],
        true,
    );
    let of = |parts: &[&str]| found(parts, "90", left);
    let stop = Exhaustion::Cfg(CfgResource::Dataflow);
    assert_eq!(of(&["FRAME OPEN", "known", "CLOSE"]).unwrap_err(), stop);
    assert!(of(&["FRAME OPEN", "90", "CLOSE known"]).is_ok());
}
