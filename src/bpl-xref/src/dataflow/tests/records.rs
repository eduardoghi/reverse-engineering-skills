//! What the search of the exception records finds in small programs.

use super::exposure::blocks;
use super::frame::Paid;
use crate::cfg::search_work;
use crate::dataflow::records;
use crate::dataflow::solve::{self, Meter, Unmetered, VisitOrder};
use crate::dataflow::state::SPENT;
use crate::dataflow::transfer::Op;
use crate::dataflow::{Hypothesis, HypothesisSet, Sets, StackDelta};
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
    let program = blocks(&texts, &edges).program;
    let mut sets = Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
    let found = records::search(&program, None, &fixpoint, &sets, &mut Unmetered);
    found.unwrap().handler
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

/// A write under a hypothesis is over a record whose place, or what is there after a call, rests on
/// it too.
#[test]
fn a_write_rests_on_no_more_than_the_record() {
    let of = |parts: &[&str]| replaces(parts, "90");
    let abi = Some(HypothesisSet::of(Hypothesis::AbiAssumed));
    // The record is opened after a call that may leave ESP at another place.
    assert_eq!(of(&["FRAME guessed OPEN", OVER]), abi);
    // mov dword ptr [ebx+4], 0, by lea ebx, [esp] before a call that may change EBX
    let by_ebx = "c7430400000000";
    let after = format!("8d1c24 known {by_ebx}");
    assert_eq!(of(&["FRAME OPEN", &after, "CLOSE"]), abi);
    // The same by lea ebx, [esp-12], with the record after the call.
    let certain = "FRAME 8d5c24f4 known OPEN";
    assert_eq!(of(&[certain, by_ebx, "CLOSE"]), None);
    // mov ebx, number; mov [esp+4], ebx, with the number of the handler
    let same = |before: &str| of(&[&format!("FRAME bb00404000 {before} OPEN"), "895c2404"]);
    assert_eq!(same(""), None);
    assert_eq!(same("known"), Some(HypothesisSet::EMPTY));
    // mov ebx, 2; mov ecx, ebx; lea edi, [esp]; rep stosd, with a count that is not certain
    let times = |between: &str| format!("bb02000000 {between} 89d9 8d3c24 f3ab");
    assert_eq!(of(&["FRAME OPEN", &times("")]), Some(HypothesisSet::EMPTY));
    assert_eq!(of(&["FRAME OPEN", &times("known")]), None);
    // and esi, 7; mov [esp+4*esi], eax, and the same with a call between them that may change ESI
    assert_eq!(
        of(&["FRAME OPEN", "83e607 8904b4"]),
        Some(HypothesisSet::EMPTY)
    );
    assert_eq!(of(&["FRAME OPEN", "83e607 known 8904b4"]), None);
    // The first write rests on nothing.
    let both = format!("8d1c24 {OVER} known {by_ebx}");
    let nothing = Some(HypothesisSet::EMPTY);
    assert_eq!(of(&["FRAME OPEN", &both, "CLOSE"]), nothing);
}

/// The dataflow has no position where ESP is not known, after the call that links the record of a
/// constructor, so what the write rests on is what the place of that record does.
#[test]
fn a_write_in_a_constructor_rests_on_the_place_of_its_record() {
    let of = |before: &str| {
        let program = blocks(&[&format!("{before} links {OVER}")], &[vec![]]).program;
        let links = |op: &Op| match *op {
            Op::Call { summary } => {
                program.summaries[summary as usize].stack == StackDelta::LinksFrame
            }
            _ => false,
        };
        let call = program.ops.iter().position(links).unwrap() as u32;
        let mut sets = Sets::default();
        let order = VisitOrder::ReversePostorder;
        let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
        let found = records::search(&program, Some(call), &fixpoint, &sets, &mut Unmetered);
        found.unwrap().handler
    };
    let abi = HypothesisSet::of(Hypothesis::AbiAssumed);
    assert_eq!(of("FRAME"), Some(HypothesisSet::EMPTY));
    assert_eq!(of("FRAME guessed"), Some(abi));
}
