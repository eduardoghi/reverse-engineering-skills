//! The lists that go on through the places of the frame that the dataflow lost.

use super::super::definition::{TraceBuffers, trace_function};
use super::local::{HOLDER, TYPE_CELL, clear, clearing, typed};
use super::*;
use crate::dataflow::frame::{LocalStats, PRETENDED_LOCAL_CEILING};
use crate::dataflow::{DefSite, Hypothesis, Origin, Unfollowed};
use crate::program::Supposition;

const CHAIN: u32 = 0x1500;
/// Places of the frame that the object of [`CHAIN`] goes through.
const LINKS: u8 = 4;
/// Bytes of the code of each one, and those before the first one.
const LINK: u32 = 13;
const ENTER: u32 = 6;

/// `push ebp; mov ebp, esp; sub esp, 20h`, and for each place P `mov [P], eax; lea edx, [ebp-4];
/// call [ecx]; mov eax, [P]; mov eax, [eax]`.
fn chain() -> Vec<u8> {
    let mut pe = Pe::new();
    pe.export("@Unit@Chain$qqrv", CHAIN);
    let mut code = vec![0x55, 0x89, 0xe5, 0x83, 0xec, 0x20];
    for link in 0..LINKS {
        let place = 0xf8 - 4 * link;
        code.extend([0x89, 0x45, place, 0x8d, 0x55, 0xfc, 0xff, 0x11]);
        code.extend([0x8b, 0x45, place, 0x8b, 0]);
    }
    code.extend([0xc9, 0xc3]);
    pe.code(CHAIN, &code);
    pe.build()
}

/// EAX after the first `links` places.
fn after(links: u8) -> DefinitionQuery {
    DefinitionQuery {
        function: va(CHAIN),
        point: Point::Before(va(CHAIN + ENTER + LINK * u32::from(links))),
        reg: EAX,
    }
}

type Past = Option<(HypothesisSet, ProgramSet)>;
type List = Result<Vec<(DefSite, Origin)>, Refusal>;
const ALL: Past = Some((HypothesisSet::ALL, ProgramSet::ALL));

/// All but what the function clears.
fn without_areas() -> Past {
    let others = Supposition::ALL.into_iter();
    let others = others.filter(|&one| one != Supposition::CleanupBounds);
    let others = others.fold(ProgramSet::EMPTY, |all, one| all.union(ProgramSet::of(one)));
    Some((HypothesisSet::ALL, others))
}

/// The lists of each of `queries`, asked one after the other of one session.
fn lists(
    indexed: &Indexed<'_>,
    limits: CfgLimits,
    past: Past,
    queries: &[DefinitionQuery],
) -> (Vec<List>, LocalStats) {
    let (out, stats, _) = costly_lists(indexed, limits, past, queries);
    (out, stats)
}

/// With the work and the memory that they took.
fn costly_lists(
    indexed: &Indexed<'_>,
    limits: CfgLimits,
    past: Past,
    queries: &[DefinitionQuery],
) -> (Vec<List>, LocalStats, [u64; 2]) {
    let queries: Vec<_> = queries.iter().map(|&query| (past, query)).collect();
    let mut parent = Budget::default();
    let (out, stats) = lists_paid(indexed, limits, &queries, &mut parent);
    let used = parent.used();
    (out, stats, [used.work, used.memory_bytes])
}

/// The same with what each one accepts.
fn lists_of(
    indexed: &Indexed<'_>,
    limits: CfgLimits,
    queries: &[(Past, DefinitionQuery)],
) -> (Vec<List>, LocalStats) {
    lists_paid(indexed, limits, queries, &mut Budget::default())
}

/// The same, paid by `parent`.
fn lists_paid(
    indexed: &Indexed<'_>,
    limits: CfgLimits,
    queries: &[(Past, DefinitionQuery)],
    parent: &mut Budget,
) -> (Vec<List>, LocalStats) {
    let mut cache = FlowCache::new();
    let mut cfg = CfgBudget::new(parent, limits);
    let mut session = ValueSession::new();
    let mut buffers = TraceBuffers::new();
    let mut out = Vec::new();
    for (past, query) in queries {
        let list = trace_function(
            &mut session,
            &tables(indexed),
            &mut cache,
            &mut cfg,
            std::slice::from_ref(query),
            &mut |_, _| Ok(false),
            *past,
            &mut buffers,
        )
        .unwrap();
        out.push(list.map(|()| buffers.trace.origins().to_vec()));
        assert_eq!(cfg.temp_bytes(), 0);
    }
    (out, session.locals)
}

fn count(list: &List, which: impl Fn(&Origin) -> bool) -> usize {
    let list = list.as_ref().unwrap();
    list.iter().filter(|(_, origin)| which(origin)).count()
}

fn is_lost(origin: &Origin) -> bool {
    matches!(origin, Origin::Unfollowed(Unfollowed::Lost))
}

/// However long the chain, the pass runs twice at most, and what it found serves the lists after.
#[test]
fn a_list_goes_on_through_the_lost_places() {
    let data = chain();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let ask = |past, queries: &[_]| lists(&indexed, large(), past, queries);
    let last = [after(LINKS)];
    let private = ProgramSet::of(Supposition::PrivateLocals);
    let refused = [
        None,
        Some((HypothesisSet::ALL, ProgramSet::EMPTY)),
        Some((HypothesisSet::EMPTY, ProgramSet::ALL)),
    ];
    for past in refused {
        let (found, stats) = ask(past, &last);
        assert_eq!(found[0].as_ref().unwrap().len(), 2, "{found:?}");
        assert_eq!(count(&found[0], is_lost), 1);
        assert_eq!(stats.runs, u64::from(past.is_some()));
    }
    // Every load is past a call that may not return.
    let returns = HypothesisSet::of(Hypothesis::Returns);
    let is_stored = |origin: &Origin| match origin {
        Origin::Stored {
            nil,
            program,
            reach,
            ..
        } => !nil && private.is_subset(*program) && *reach == returns,
        _ => false,
    };
    let (found, stats) = ask(ALL, &last);
    assert_eq!(count(&found[0], is_stored), usize::from(LINKS));
    assert_eq!(count(&found[0], is_lost), 0);
    assert_eq!(count(&found[0], |origin| *origin == Origin::Entry), 1);
    assert_eq!((stats.runs, stats.disagree), (2, 0));

    let queries: Vec<_> = (1..=LINKS).chain([LINKS]).map(after).collect();
    let (together, stats) = ask(ALL, &queries);
    assert_eq!(stats.runs, 2);
    for (query, list) in queries.into_iter().zip(together) {
        assert_eq!(ask(ALL, &[query]).0[0], list);
    }
}

/// What a function clears changes what the pass finds, and who asks with it or without it gets
/// what it would get alone, whoever asked before.
#[test]
fn a_list_does_not_depend_on_what_an_earlier_one_accepted() {
    let (data, load) = clearing(&[], 12, &clear(8, 0));
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let query = DefinitionQuery {
        function: va(HOLDER),
        point: Point::Before(va(load + 3)),
        reg: ECX,
    };
    let without = without_areas();
    let ask = |asked: &[Past]| {
        let queries: Vec<_> = asked.iter().map(|&past| (past, query)).collect();
        lists_of(&indexed, large(), &queries)
    };
    let alone = [ALL, without].map(|past| ask(&[past]).0.remove(0));
    assert_eq!(count(&alone[0], is_lost), 0, "{alone:?}");
    assert_eq!(count(&alone[1], is_lost), 1, "{alone:?}");
    let [with, bare] = alone;
    let (found, stats) = ask(&[without, ALL, without, ALL]);
    assert_eq!(
        found,
        [bare.clone(), with.clone(), bare.clone(), with.clone()]
    );
    assert_eq!(stats.runs, 2);
    let (found, stats) = ask(&[ALL, without, ALL]);
    assert_eq!(found, [with.clone(), bare, with]);
    assert_eq!(stats.runs, 1);
}

/// What the record of the type says of an area that the function initializes takes the answer away.
#[test]
fn a_list_reads_the_types_of_what_the_function_clears() {
    let (data, load) = clearing(&typed(12, 3, TYPE_CELL), 12, &clear(8, 0));
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let query = DefinitionQuery {
        function: va(HOLDER),
        point: Point::Before(va(load + 3)),
        reg: ECX,
    };
    let (found, _) = lists(&indexed, large(), ALL, &[query]);
    assert_eq!(count(&found[0], is_lost), 1, "{found:?}");
}

/// The calls that clear are listed once for a function, however many times the pass runs, and the
/// list is paid.
#[test]
fn the_calls_that_clear_are_listed_and_paid_once() {
    let data = chain();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let used = |past, links| {
        let mut parent = Budget::default();
        let (_, stats) = lists_paid(&indexed, large(), &[(past, after(links))], &mut parent);
        (stats.runs, parent.used().work)
    };
    let [once, twice] = [1, LINKS].map(|links| {
        let [with, without] = [ALL, without_areas()].map(|past| used(past, links));
        assert_eq!(with.0, without.0);
        (with.0, with.1 - without.1)
    });
    assert_eq!((once.0, twice.0), (1, 2));
    assert!(once.1 > 0);
    assert_eq!(once.1, twice.1);
}

/// Where the dataflow only says what instruction gave the value, the place has what that left, and
/// the answer still supposes that nobody else wrote it.
#[test]
fn a_place_with_the_result_of_a_call_is_told_from_it() {
    let mut pe = Pe::new();
    pe.export("@Unit@Chain$qqrv", CHAIN);
    // push ebp; mov ebp, esp; sub esp, 20h; call LOAD; mov [ebp-8], eax; mov eax, [ebp-8]; nop
    let code = [
        0x55, 0x89, 0xe5, 0x83, 0xec, 0x20, 0xe8, 0xf5, 0, 0, 0, 0x89, 0x45, 0xf8, 0x8b, 0x45,
        0xf8, 0x90, 0xc9, 0xc3,
    ];
    pe.code(CHAIN, &code);
    // LOAD, which gives the stack back, is mov eax, [eax]; ret
    pe.code(CHAIN + 0x100, &[0x8b, 0, 0xc3]);
    let data = pe.build();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let query = DefinitionQuery {
        function: va(CHAIN),
        point: Point::Before(va(CHAIN + 17)),
        reg: EAX,
    };
    let (found, stats) = lists(&indexed, large(), ALL, &[query]);
    let told = (stats.runs, stats.named, stats.disagree);
    assert_eq!(told, (1, 1, 0), "{found:?}");
    let list = found[0].as_ref().unwrap();
    let call = DefSite::Operation(va(CHAIN + 6), EAX);
    let Origin::Stored {
        value,
        stores,
        moved,
        program,
        ..
    } = list[1].1
    else {
        panic!("{list:?}")
    };
    let store = DefSite::Operation(va(CHAIN + 11), EAX);
    assert_eq!((stores.sites(), moved), (&[store][..], false));
    assert_eq!(value.sites(), [call]);
    assert!(ProgramSet::of(Supposition::PrivateLocals).is_subset(program));
}

/// Both passes over the frame of a function share one ceiling.
#[test]
fn the_two_passes_have_one_ceiling() {
    let data = chain();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let run = |ceiling| {
        PRETENDED_LOCAL_CEILING.set(ceiling);
        let found = lists(&indexed, large(), ALL, &[after(LINKS)]);
        PRETENDED_LOCAL_CEILING.set(u64::MAX);
        found
    };
    let (full, stats) = run(u64::MAX);
    assert_eq!(stats.runs, 2);
    let (exact, spent) = run(stats.work);
    assert_eq!((&exact, spent.work), (&full, stats.work));
    let (less, spent) = run(stats.work - 1);
    let unread = |origin: &Origin| matches!(origin, Origin::Unfollowed(Unfollowed::Unread(_)));
    assert!(count(&less[0], unread) > 0, "{less:?}");
    assert!(spent.work < stats.work);
}

/// What the places of the frame cost besides the list that ends there, to the unit, so that nothing
/// of it is read or kept without its charge.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_costs_of_the_places_of_a_frame() {
    let costs = |data: &[u8], past, queries: &[_]| {
        let mut parent = Budget::default();
        let indexed = indexed(data, &mut parent);
        costly_lists(&indexed, large(), past, queries).2
    };
    let data = chain();
    // The last one asks again for what was kept.
    let queries = [after(1), after(LINKS), after(LINKS)];
    let refused = Some((HypothesisSet::ALL, ProgramSet::EMPTY));
    let mut found = Vec::new();
    for past in [refused, ALL] {
        let first = costs(&data, None, &queries);
        let whole = costs(&data, past, &queries);
        found.push([whole[0] - first[0], whole[1] - first[1]]);
    }
    assert_eq!(found, [[4790, 8331], [5299, 18411]]);
}

/// A smaller limit gives the same list, one that says where the quota ended it, or none.
#[test]
fn a_quota_of_the_frame_is_told_in_the_list() {
    let data = chain();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let work = |session_work| CfgLimits {
        session_work,
        ..large()
    };
    let memory = |temp_live_bytes| CfgLimits {
        temp_live_bytes,
        ..large()
    };
    let quotas: [&dyn Fn(u64) -> CfgLimits; 2] = [&work, &memory];
    let mut told = 0;
    for limits in quotas {
        let run = |limit| {
            lists(&indexed, limits(limit), ALL, &[after(LINKS)])
                .0
                .remove(0)
        };
        let full = run(1 << 30);
        assert_eq!(count(&full, is_lost), 0);
        let (mut low, mut enough) = (0, 1 << 30);
        while enough - low > 1 {
            let middle = low + (enough - low) / 2;
            match run(middle) == full {
                true => enough = middle,
                false => low = middle,
            }
        }
        let step = (enough / 200).max(1) as usize;
        for limit in (0..enough).step_by(step) {
            let list = run(limit);
            if let Err(refusal) = list {
                assert!(matches!(refusal, Refusal::Incomplete(_)), "{limit}");
            } else if list != full {
                let unread =
                    |origin: &Origin| matches!(origin, Origin::Unfollowed(Unfollowed::Unread(_)));
                assert!(count(&list, unread) > 0, "{limit} {list:?}");
                assert_eq!(count(&list, is_lost), 0);
                told += 1;
            }
        }
    }
    assert!(told > 0);
}

/// The second pass answers many loads, all before the one that the first pass answered, and the
/// next list has all of them.
#[test]
fn a_long_chain_is_listed_whole() {
    const PLACES: u32 = 90;
    let mut pe = Pe::new();
    pe.export("@Unit@Chain$qqrv", CHAIN);
    // push ebp; mov ebp, esp; sub esp, 1000h, and what [`chain`] has with places further away.
    let mut code = vec![0x55, 0x89, 0xe5, 0x81, 0xec, 0, 0x10, 0, 0];
    for place in 1..=PLACES {
        let place = (-4 * place as i32 - 4).to_le_bytes();
        code.extend([0x89, 0x85]);
        code.extend(place);
        code.extend([0x8d, 0x55, 0xfc, 0xff, 0x11, 0x8b, 0x85]);
        code.extend(place);
        code.extend([0x8b, 0]);
    }
    let end = code.len() as u32;
    code.extend([0xc9, 0xc3]);
    pe.code(CHAIN, &code);
    let data = pe.build();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let query = DefinitionQuery {
        function: va(CHAIN),
        point: Point::Before(va(CHAIN + end)),
        reg: EAX,
    };
    let (found, stats) = lists(&indexed, large(), ALL, &[query, query]);
    assert_eq!(stats.runs, 2);
    let is_stored = |origin: &Origin| matches!(origin, Origin::Stored { .. });
    assert_eq!(count(&found[0], is_stored), PLACES as usize);
    assert_eq!(found[0], found[1]);
}
