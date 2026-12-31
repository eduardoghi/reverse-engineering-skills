//! What the search of the exception records finds in small programs.

use super::exposure::blocks;
use super::frame::Paid;
use crate::dataflow::records;
use crate::dataflow::solve::{self, Unmetered, VisitOrder};
use crate::dataflow::state::SPENT;
use crate::dataflow::transfer::Op;
use crate::dataflow::{Hypothesis, HypothesisSet, Sets, StackDelta};

/// `mov dword ptr [esp+4], 0`, over the handler of a record at ESP.
const OVER: &str = "c744240400000000";
/// `mov ecx, fs:[0]` and `mov dword ptr [ecx+4], 0`.
const OVER_THE_FIRST: &str = "648b0d00000000 c7410400000000";

/// The work of the search over a function that opens a record and goes on with `text`.
fn work(text: &str) -> u64 {
    let edges = [vec![(1, false), (2, true)], vec![], vec![]];
    let program = blocks(&["FRAME OPEN", text, "90"], &edges).program;
    let mut sets = Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
    let mut paid = Paid::default();
    SPENT.with(|spent| spent.set(0));
    records::search(&program, None, &fixpoint, &sets, &mut paid).unwrap();
    paid.units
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

/// A write over a record pays for the search of what was there.
#[test]
fn a_write_over_a_record_pays_for_its_positions() {
    // mov dword ptr [esp], 0, over the link, which nothing asks about
    assert!(work(OVER) > work("c744240000000000"));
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
