//! What the search of the exception records finds in small programs.

use super::exposure::blocks;
use crate::dataflow::Sets;
use crate::dataflow::records;
use crate::dataflow::solve::{self, Unmetered, VisitOrder};

/// `mov dword ptr [esp+4], 0`, over the handler of a record at ESP.
const OVER: &str = "c744240400000000";
/// `mov ecx, fs:[0]` and `mov dword ptr [ecx+4], 0`.
const OVER_THE_FIRST: &str = "648b0d00000000 c7410400000000";

/// Whether a function whose blocks are `parts`, one after the other, replaces the handler of a
/// record. Each one with `OPEN`, which ends it, has a block with `handler` of its own.
fn replaces(parts: &[&str], handler: &str) -> bool {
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

#[test]
fn a_write_replaces_the_handler_of_a_record_that_is_linked() {
    let of = |parts: &[&str]| replaces(parts, "90");
    assert!(of(&["FRAME OPEN", OVER]));
    assert!(of(&["FRAME OPEN", OVER_THE_FIRST]));
    // lea edi, [esp+4]; mov ecx, 1; rep stosd
    assert!(of(&["FRAME OPEN", "8d7c2404 b901000000 f3ab"]));
    // The inner one is closed, and the outer one is still there.
    assert!(of(&["FRAME OPEN", "OPEN", &format!("CLOSE {OVER}")]));
    // mov dword ptr [esp-8], 0, where the handler was
    assert!(!of(&["FRAME OPEN", "CLOSE c74424f800000000"]));
    // The RTL takes the record out before the handler runs.
    assert!(!replaces(&["FRAME OPEN", "90"], OVER_THE_FIRST));
}
