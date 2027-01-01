//! The lists of `Analysis::traces`. Each origin against queries of definitions at its own
//! instruction, what the list costs, the constants that follow the image and the quotas.

use super::definitions::of;
use super::*;
use bpl_xref::abi::Target;
use bpl_xref::dataflow::{Arguments, DefSite, DefinitionStats, Origin, Part, Reaching, Unfollowed};
use bpl_xref::values::{
    AskedValue, DefEvidence, DefinitionAnswer, DefinitionQuery, Refusal, Trace, TraceReader, Traced,
};

type Lists = Vec<(Va, Vec<DefinitionQuery>, Result<Trace, Refusal>)>;

/// Keeps every list, following the calls that `wants` says.
struct Keep<F> {
    wants: F,
    asked: Vec<Target>,
    lists: Lists,
}

impl<F: FnMut(Target) -> bool> TraceReader for Keep<F> {
    fn wants(&mut self, target: Target, _: &mut Budget) -> bpl_xref::Result<bool> {
        self.asked.push(target);
        Ok((self.wants)(target))
    }

    fn read(&mut self, traced: Traced<'_>, _: &mut Budget) -> bpl_xref::Result<()> {
        let list = traced.list.cloned();
        self.lists
            .push((traced.function, traced.queries.to_vec(), list));
        Ok(())
    }
}

fn keep<F: FnMut(Target) -> bool>(wants: F) -> Keep<F> {
    Keep {
        wants,
        asked: Vec::new(),
        lists: Vec::new(),
    }
}

fn lists(
    data: &[u8],
    queries: &[DefinitionQuery],
    wants: impl FnMut(Target) -> bool,
) -> (Lists, Vec<Target>, DefinitionStats) {
    let mut budget = Budget::new(generous());
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut reader = keep(wants);
    analysis.traces(queries, &mut reader).unwrap();
    (reader.lists, reader.asked, analysis.definition_stats())
}

/// The list of the only function asked.
fn list(data: &[u8], queries: &[DefinitionQuery]) -> Trace {
    let (mut lists, ..) = lists(data, queries, |_| true);
    assert_eq!(lists.len(), 1);
    lists.remove(0).2.unwrap()
}

fn origin(list: &Trace, site: DefSite) -> Origin {
    let found = list.origins().iter().find(|(of, _)| *of == site);
    found.unwrap_or_else(|| panic!("{site:?}")).1
}

/// What an instruction of the list read, with the register of each.
fn reads(origin: Origin) -> Vec<(Option<Gpr>, Reaching)> {
    match origin {
        Origin::Load { base, .. } => vec![(None, base)],
        Origin::Call {
            arguments: Some(Arguments { eax, edx, .. }),
            ..
        } => vec![(Some(EAX), eax), (Some(EDX), edx)],
        _ => Vec::new(),
    }
}

fn same(read: Reaching, answer: &DefinitionAnswer) {
    let DefEvidence::Proven { values, .. } = answer.evidence() else {
        panic!("{answer:?}")
    };
    let from = answer.assert_under(HypothesisSet::ALL, Default::default());
    assert_eq!((Some(&read.from), read.values), (from, values));
}

/// A function that goes twice around a loop with loads, calls, a join and a frame.
fn walking() -> Vec<u8> {
    let mut pe = Pe::new();
    pe.export("@Unit@Walk$qqrv", CALLER);
    pe.export("@Unit@Leaf$qqrv", LEAF);
    let mut code = vec![
        0x55, // push ebp
        0x8b, 0xec, // mov ebp, esp
        0x53, // push ebx
        0x8b, 0xd8, // mov ebx, eax
        // 6
        0x8b, 0x43, 0x08, // mov eax, [ebx+8]
        0x8b, 0x50, 0x04, // mov edx, [eax+4]
    ];
    let site = CALLER + code.len() as u32;
    code.extend(call(site, LEAF));
    code.extend([
        // 17
        0x8b, 0xd8, // mov ebx, eax
        0x85, 0xdb, // test ebx, ebx
        0x75, 0xef, // jnz 6
        // 23
        0x8b, 0x45, 0xfc, // mov eax, [ebp-4]
        0x8b, 0x0b, // mov ecx, [ebx]
        0x5b, // pop ebx
        0x5d, // pop ebp
        0xc3,
    ]);
    pe.code(CALLER, &code);
    pe.code(LEAF, &[0xc3]);
    pe.build()
}

/// Every register at every instruction that the function has.
fn everywhere(function: u32, starts: &[u32]) -> Vec<DefinitionQuery> {
    let at = |&start: &u32| {
        (0..GPRS as Gpr).map(move |r| of(function, Point::Before(va(function + start)), r))
    };
    starts.iter().flat_map(at).collect()
}

/// A list has what the queries of definitions say of each register that its instructions read,
/// each definition once, and is closed over them.
#[test]
fn an_origin_has_what_a_query_before_its_instruction_answers() {
    let data = walking();
    let starts = [0, 1, 3, 4, 6, 9, 12, 17, 19, 23, 26, 28, 29, 30];
    let queries = everywhere(CALLER, &starts);
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let all = analysis.definitions(&queries).unwrap().answers;
    let (mut loads, mut calls) = (0, 0);
    for (query, answer) in queries.iter().zip(&all) {
        let mut reader = keep(|_| true);
        analysis.traces(&[*query], &mut reader).unwrap();
        let list = reader.lists.remove(0).2.unwrap();
        let [
            Ok(AskedValue {
                read,
                reach,
                program,
            }),
        ] = list.asked()
        else {
            panic!("{query:?}")
        };
        same(*read, answer);
        let DefEvidence::Proven {
            reach: own,
            program: supposed,
            ..
        } = answer.evidence()
        else {
            unreachable!()
        };
        assert_eq!((*reach, *program), (own, supposed));
        assert!(list.origins().is_sorted_by(|one, two| one.0 < two.0));
        let mut needed: Vec<DefSite> = read.sites().to_vec();
        for &(site, origin) in list.origins() {
            if let Origin::Held { entry, .. } = origin {
                needed.extend(entry.sites());
            }
            for (reg, read) in reads(origin) {
                let DefSite::Operation(at, _) = site else {
                    panic!("{site:?}")
                };
                // The base of each load of the function, by its bytes.
                let base = match (at.0 - va(CALLER).0) as u32 {
                    6 | 26 => EBX,
                    9 => EAX,
                    23 => EBP,
                    _ => reg.unwrap_or(ESP),
                };
                let query = of(CALLER, Point::Before(at), base);
                same(read, &analysis.definitions(&[query]).unwrap().answers[0]);
                needed.extend(read.sites());
                loads += u32::from(reg.is_none());
                calls += u32::from(reg.is_some());
            }
        }
        needed.sort();
        needed.dedup();
        let sites: Vec<_> = list.origins().iter().map(|origin| origin.0).collect();
        assert_eq!(sites, needed);
    }
    assert!(loads > 30 && calls > 30, "{loads} {calls}");
}

/// What an instruction reads supposes what the calls before it do.
#[test]
fn an_origin_has_the_hypotheses_of_the_calls_before_it() {
    // push ebx; mov ebx, eax; call; mov ecx, [ebx+4]
    let mut code = vec![0x53, 0x8b, 0xd8];
    code.extend(call(CALLER + 3, LEAF));
    code.extend([0x8b, 0x4b, 4, 0xeb, 0xfe]);
    // jmp eax, so only the convention says that EBX is kept
    for (body, expected) in [
        (&[0xc3][..], HypothesisSet::EMPTY),
        (&[0xff, 0xe0], HypothesisSet::of(Hypothesis::AbiAssumed)),
    ] {
        let mut pe = Pe::new();
        pe.export("@Unit@One$qqrv", CALLER);
        pe.export("@Unit@Leaf$qqrv", LEAF);
        pe.code(CALLER, &code);
        pe.code(LEAF, body);
        let point = Point::Before(va(CALLER + 11));
        let list = list(&pe.build(), &[of(CALLER, point, ECX)]);
        let read = list.asked()[0].unwrap().read;
        let Origin::Load { base, .. } = origin(&list, read.sites()[0]) else {
            panic!("{list:?}")
        };
        assert_eq!(base.sites(), [DefSite::Entry(EAX)]);
        assert_eq!(base.values, expected);
    }
}

/// Each kind of instruction, by the register that it defines.
#[test]
fn each_instruction_has_its_kind_of_origin() {
    let cell = va(0x3000).0 as u32;
    let [a, b, c, d] = cell.to_le_bytes();
    let whole = |value| Origin::Constant {
        value,
        part: Part::Full,
        address: false,
    };
    let why = Origin::Unfollowed;
    let cases: [(&[u8], Gpr, Option<Origin>); 21] = [
        (&[0xb9, 7, 0, 0, 0], ECX, Some(whole(7))), // mov ecx, 7
        (&[0x33, 0xc9], ECX, Some(whole(0))),       // xor ecx, ecx
        (&[0x2b, 0xc9], ECX, Some(whole(0))),       // sub ecx, ecx
        (
            &[0xb2, 1], // mov dl, 1
            EDX,
            Some(Origin::Constant {
                value: 1,
                part: Part::Low8,
                address: false,
            }),
        ),
        (&[0x33, 0xca], ECX, Some(why(Unfollowed::Calculated))), // xor ecx, edx
        (&[0x41], ECX, Some(why(Unfollowed::Calculated))),       // inc ecx
        (&[0x8d, 0x48, 4], ECX, Some(why(Unfollowed::Calculated))), // lea ecx, [eax+4]
        (&[0x0f, 0xb6, 0x08], ECX, Some(why(Unfollowed::Calculated))), // movzx ecx, [eax]
        (&[0x8a, 0x08], ECX, Some(why(Unfollowed::Address))),    // mov cl, [eax]
        (&[0x8b, 0x0c, 0x90], ECX, Some(why(Unfollowed::Address))), // mov ecx, [eax+edx*4]
        (&[0x64, 0x8b, 0x08], ECX, Some(why(Unfollowed::Address))), // mov ecx, fs:[eax]
        (&[0x8b, 0x0c, 0x24], ECX, Some(why(Unfollowed::Frame))), // mov ecx, [esp]
        (&[0x51, 0x59], ECX, Some(why(Unfollowed::Frame))),      // push ecx; pop ecx
        (&[0x51, 0x59], ESP, Some(why(Unfollowed::Frame))),
        (&[0x83, 0xec, 4], ESP, Some(why(Unfollowed::Frame))), // sub esp, 4
        (&[0x87, 0x08], ECX, Some(why(Unfollowed::Address))),  // xchg [eax], ecx
        (&[0x8b, 0x48, 0xfc], ECX, None),                      // mov ecx, [eax-4]
        (&[0x8b, 0x4d, 8], ECX, None),                         // mov ecx, [ebp+8]
        (&[0x90], ECX, Some(Origin::Entry)),
        (
            &[0x8b, 0x0d, a, b, c, d], // mov ecx, [cell]
            ECX,
            Some(Origin::Cell {
                at: Va(u64::from(cell)),
                address: false,
            }),
        ),
        (&[0xb9, a, b, c, d], ECX, Some(whole(cell))),
    ];
    for (code, reg, expected) in cases {
        let mut pe = Pe::new();
        pe.export("@Unit@One$qqrv", CALLER);
        pe.export("@Unit@Leaf$qqrv", LEAF);
        pe.code(CALLER, code);
        let end = CALLER + code.len() as u32;
        pe.code(end, &[0x90, 0xeb, 0xfe]);
        // The image has relocations, none of which is of this code.
        pe.code(LEAF, &[0xa1, a, b, c, d, 0xc3]);
        pe.relocations.push(LEAF + 1);
        let list = list(&pe.build(), &[of(CALLER, Point::Before(va(end)), reg)]);
        let read = list.asked()[0].unwrap().read;
        let [site] = read.sites() else {
            panic!("{code:x?}")
        };
        let found = origin(&list, *site);
        match expected {
            Some(expected) => assert_eq!(found, expected, "{code:x?}"),
            None => {
                let Origin::Load { base, disp } = found else {
                    panic!("{code:x?} {found:?}")
                };
                let (reg, offset) = if code[1] == 0x48 { (EAX, -4) } else { (EBP, 8) };
                assert_eq!(base.sites(), [DefSite::Entry(reg)]);
                assert_eq!(disp, offset);
            }
        }
    }
}

/// The value of `reg` at `point`, as the analysis alone gives it, with all that it supposes.
fn value_at(data: &[u8], point: Point, reg: Gpr) -> Option<(Value, HypothesisSet, HypothesisSet)> {
    let mut budget = Budget::new(generous());
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let query = ValueQuery {
        function: va(CALLER),
        point,
        location: Location::Reg(reg),
    };
    let values = analysis.values(&[query]).unwrap();
    let answer = &values.answers[0];
    let Evidence::Proven { hypotheses, reach } = answer.evidence() else {
        return None;
    };
    Some((*answer.assert()?, hypotheses, reach))
}

/// A load of the frame leads to the entry of a register only when the whole dword has all of what
/// it had, in the state right before the load.
#[test]
fn a_place_of_the_frame_leads_to_the_entry_that_it_holds() {
    // push ebp; mov ebp, esp; push eax
    const KEPT: [u8; 4] = [0x55, 0x8b, 0xec, 0x50];
    const SHARED: u32 = LEAF;
    const NESTED: u32 = LEAF + 0x20;
    const OTHER: u32 = LEAF + 0x40;
    let framed = |rest: &[u8]| [&KEPT[..], rest].concat();
    let with_call = |before: &[u8], target, after: &[u8]| {
        let mut code = framed(before);
        code.extend(call(CALLER + code.len() as u32, target));
        code.extend(after);
        code
    };
    // Each ends with the load, of three bytes.
    let cases: Vec<(&str, Vec<u8>, Gpr, Option<Gpr>)> = vec![
        (
            "mov ecx, [ebp-4]",
            framed(&[0x8b, 0x4d, 0xfc]),
            ECX,
            Some(EAX),
        ),
        (
            "push edx; mov ecx, [esp+4]",
            framed(&[0x52, 0x8b, 0x4c, 0x24, 4]),
            ECX,
            Some(EAX),
        ),
        (
            "mov [ebp-4], edx; mov ecx, [ebp-4]",
            framed(&[0x89, 0x55, 0xfc, 0x8b, 0x4d, 0xfc]),
            ECX,
            Some(EDX),
        ),
        // The base is lost with the load.
        (
            "mov ebp, [ebp-4]",
            framed(&[0x8b, 0x6d, 0xfc]),
            EBP,
            Some(EAX),
        ),
        // In another block.
        (
            "jmp next; mov ecx, [ebp-4]",
            framed(&[0xeb, 0, 0x8b, 0x4d, 0xfc]),
            ECX,
            Some(EAX),
        ),
        // What the caller had in EBP.
        ("mov ecx, [ebp]", framed(&[0x8b, 0x4d, 0]), ECX, Some(EBP)),
        (
            "inc eax; mov [ebp-4], eax; mov ecx, [ebp-4]",
            framed(&[0x40, 0x89, 0x45, 0xfc, 0x8b, 0x4d, 0xfc]),
            ECX,
            None,
        ),
        (
            "mov [ebp-4], 7; mov ecx, [ebp-4]",
            framed(&[0xc7, 0x45, 0xfc, 7, 0, 0, 0, 0x8b, 0x4d, 0xfc]),
            ECX,
            None,
        ),
        // The position of ESP on the entry.
        (
            "lea eax, [ebp+4]; mov [ebp-4], eax; mov ecx, [ebp-4]",
            framed(&[0x8d, 0x45, 4, 0x89, 0x45, 0xfc, 0x8b, 0x4d, 0xfc]),
            ECX,
            None,
        ),
        (
            "mov byte [ebp-4], 1; mov ecx, [ebp-4]",
            framed(&[0xc6, 0x45, 0xfc, 1, 0x8b, 0x4d, 0xfc]),
            ECX,
            None,
        ),
        // Half of one and half of the other.
        (
            "push edx; mov ecx, [ebp-6]",
            framed(&[0x52, 0x8b, 0x4d, 0xfa]),
            ECX,
            None,
        ),
        ("mov cl, [ebp-4]", framed(&[0x8a, 0x4d, 0xfc]), ECX, None),
        ("mov ecx, [ebp+8]", framed(&[0x8b, 0x4d, 8]), ECX, None),
        (
            "call; mov ecx, [ebp-4]",
            with_call(&[], WEAK, &[0x8b, 0x4d, 0xfc]),
            ECX,
            Some(EAX),
        ),
        // The routine writes EDX there.
        (
            "call one without a frame of its own; mov ecx, [ebp-4]",
            with_call(&[], SHARED, &[0x8b, 0x4d, 0xfc]),
            ECX,
            Some(EDX),
        ),
        (
            "call one that reads EBP of the caller; mov ecx, [ebp-4]",
            with_call(&[], NESTED, &[0x8b, 0x4d, 0xfc]),
            ECX,
            Some(EDX),
        ),
        (
            "call one that leaves another value; mov ecx, [ebp-4]",
            with_call(&[], OTHER, &[0x8b, 0x4d, 0xfc]),
            ECX,
            None,
        ),
        // The routine receives the frame, as a nested one does, and can write there.
        (
            "push ebp; call; pop ecx; mov ecx, [ebp-4]",
            with_call(&[0x55], WEAK, &[0x59, 0x8b, 0x4d, 0xfc]),
            ECX,
            None,
        ),
    ];
    let mut supposed = Vec::new();
    for (name, code, reg, expected) in cases {
        let mut pe = Pe::new();
        pe.export("@Unit@One$qqrv", CALLER);
        pe.export("@Unit@Weak$qqrv", WEAK);
        pe.export("@Unit@Shared$qqrv", SHARED);
        pe.export("@Unit@Nested$qqrv", NESTED);
        pe.export("@Unit@Other$qqrv", OTHER);
        pe.code(CALLER, &code);
        let end = CALLER + code.len() as u32;
        pe.code(end, &[0xeb, 0xfe]); // jmp to itself
        // jmp eax, so only the convention says what the routine keeps
        pe.code(WEAK, &[0xff, 0xe0]);
        // mov [ebp-4], edx; ret
        pe.code(SHARED, &[0x89, 0x55, 0xfc, 0xc3]);
        // push ebp; mov ebp, esp; mov eax, [ebp]; mov [eax-4], edx; pop ebp; ret
        let nested = [
            0x55, 0x8b, 0xec, 0x8b, 0x45, 0, 0x89, 0x50, 0xfc, 0x5d, 0xc3,
        ];
        pe.code(NESTED, &nested);
        // inc edx; mov [ebp-4], edx; ret
        pe.code(OTHER, &[0x42, 0x89, 0x55, 0xfc, 0xc3]);
        let data = pe.build();
        let point = Point::Before(va(end));
        let list = list(&data, &[of(CALLER, point, reg)]);
        let read = list.asked()[0].unwrap().read;
        let &[site] = read.sites() else {
            panic!("{name}")
        };
        let found = match origin(&list, site) {
            Origin::Held { entry, reach } => {
                let &[DefSite::Entry(of)] = entry.sites() else {
                    panic!("{name} {entry:?}")
                };
                assert_eq!(origin(&list, DefSite::Entry(of)), Origin::Entry);
                if !entry.values.is_empty() {
                    supposed.push(name);
                }
                // The load is read as the analysis alone does.
                let same = (Value::Entry { reg: of, delta: 0 }, entry.values, reach);
                assert_eq!(value_at(&data, point, reg), Some(same), "{name}");
                Some(of)
            }
            _ => None,
        };
        assert_eq!(found, expected, "{name}");
    }
    // By the convention, and by the frame of the routine that reads EBP from it.
    let all = [
        "call; mov ecx, [ebp-4]",
        "call one that reads EBP of the caller; mov ecx, [ebp-4]",
    ];
    assert_eq!(supposed, all);
}

/// A block is replayed once for all of its loads of the frame, and only up to the last one.
#[test]
fn a_block_is_replayed_once_for_its_loads_of_the_frame() {
    let spent = |before: u32, after: u32, queries: &[Gpr]| {
        let mut code = vec![0x50]; // push eax
        code.extend(std::iter::repeat_n(0x90, before as usize));
        code.extend([0x8b, 0x0c, 0x24]); // mov ecx, [esp]
        code.extend([0x8b, 0x14, 0x24]); // mov edx, [esp]
        let read = CALLER + code.len() as u32;
        code.extend(std::iter::repeat_n(0x90, after as usize));
        code.extend([0xeb, 0xfe]); // jmp to itself
        let mut pe = Pe::new();
        pe.export("@Unit@One$qqrv", CALLER);
        pe.code(CALLER, &code);
        let queries: Vec<_> = queries
            .iter()
            .map(|&reg| of(CALLER, Point::Before(va(read)), reg))
            .collect();
        let (lists, _, stats) = lists(&pe.build(), &queries, |_| true);
        let Some((.., list)) = lists.first() else {
            return stats.close_work;
        };
        let list = list.as_ref().unwrap();
        for asked in list.asked() {
            let site = asked.unwrap().read.from.single().unwrap();
            assert!(matches!(origin(list, site), Origin::Held { .. }));
        }
        stats.close_work
    };
    let (none, one, both) = (
        spent(40, 0, &[]),
        spent(40, 0, &[EDX]),
        spent(40, 0, &[ECX, EDX]),
    );
    // The step of an instruction costs eight, and the search of the loads one.
    assert!(one - none >= 42 * 8, "{none} {one}");
    assert!(both - one < 42, "{one} {both}");
    // One more to look for the last load, and a few more steps in the searches of the code. What
    // comes after the last load is only looked at.
    let (before, after) = (spent(80, 0, &[EDX]) - one, spent(40, 40, &[EDX]) - one);
    assert!(
        (360..370).contains(&before) && (40..50).contains(&after),
        "{before} {after}"
    );
}

/// A constant or a cell is an address of the image only where the loader would change it.
#[test]
fn a_constant_is_an_address_only_with_a_relocation() {
    let cell = (va(0x3000).0 as u32).to_le_bytes();
    let mut code = vec![0xb9]; // mov ecx, cell
    code.extend(cell);
    code.extend([0x8b, 0x15]); // mov edx, [cell]
    code.extend(cell);
    code.extend([0xb8]); // mov eax, cell, the last one of its block
    code.extend(cell);
    code.extend([0xeb, 0x00, 0xc3]);
    for (relocated, other, damaged) in [
        (vec![1, 7, 12], true, false),
        (vec![1], true, false),
        (vec![], true, false),
        // One in the middle of the constant is of something else.
        (vec![2, 6, 13], true, false),
        // Without any relocation the image cannot move.
        (vec![], false, false),
        // A table that cannot be read says nothing.
        (vec![1, 7, 12], true, true),
    ] {
        let mut pe = Pe::new();
        pe.export("@Unit@One$qqrv", CALLER);
        pe.export("@Unit@Leaf$qqrv", LEAF);
        pe.code(CALLER, &code);
        pe.code(LEAF, &[0xa1, 0, 0, 0, 0, 0xc3]);
        pe.relocations
            .extend(relocated.iter().map(|at| CALLER + at));
        if other {
            pe.relocations.push(LEAF + 1);
        }
        let end = CALLER + code.len() as u32 - 1;
        let queries = [EAX, ECX, EDX].map(|reg| of(CALLER, Point::Before(va(end)), reg));
        let mut data = pe.build();
        if damaged {
            // The first block says that it is larger than the table.
            let table = HEADERS + TEXT_RAW + DATA_RAW;
            data[table + 4..table + 8].copy_from_slice(&u32::MAX.to_le_bytes());
        }
        let list = list(&data, &queries);
        let found = list.origins().iter().map(|&(_, origin)| match origin {
            Origin::Constant { address, .. } | Origin::Cell { address, .. } => address,
            other => panic!("{other:?}"),
        });
        let expected = [1, 7, 12].map(|at| !damaged && (!other || relocated.contains(&at)));
        assert_eq!(found.collect::<Vec<_>>(), expected, "{relocated:?}");
    }
}

/// A list asks only about the calls that it needs, once each, and follows only the ones
/// wanted.
#[test]
fn a_list_follows_the_calls_that_its_reader_wants() {
    let mut pe = Pe::new();
    pe.export("@Unit@Two$qqrv", CALLER);
    pe.export("@Unit@Leaf$qqrv", LEAF);
    pe.export("@Unit@Other$qqrv", WEAK);
    let mut code = vec![0xba, 1, 0, 0, 0]; // mov edx, 1
    code.extend(call(CALLER + 5, LEAF));
    code.extend([0x8b, 0xd8]); // mov ebx, eax
    code.extend(call(CALLER + 12, WEAK));
    code.extend([0x8b, 0xc3, 0xc3]); // mov eax, ebx
    pe.code(CALLER, &code);
    // Each writes EAX, so its body does not keep it.
    pe.code(LEAF, &[0x31, 0xc0, 0xc3]);
    pe.code(WEAK, &[0x31, 0xc0, 0xc3]);
    let data = pe.build();
    let (first, second) = (Target::Local(LEAF), Target::Local(WEAK));
    let asked = |after: u32| [of(CALLER, Point::Before(va(CALLER + after)), EAX)];
    for (after, target, wanted) in [
        (19, first, true),
        (19, first, false),
        (17, second, true),
        (17, second, false),
    ] {
        let (found, targets, _) = lists(&data, &asked(after), |_| wanted);
        // The second call receives the result of the first one.
        let behind = (wanted && target == second).then_some(first);
        let expected: Vec<_> = [target].into_iter().chain(behind).collect();
        assert_eq!(targets, expected);
        let list = found[0].2.as_ref().unwrap();
        let read = list.asked()[0].unwrap().read;
        let Origin::Call {
            target: found,
            arguments,
        } = origin(list, read.sites()[0])
        else {
            panic!("{list:?}")
        };
        assert_eq!((found, arguments.is_some()), (target, wanted));
        if !wanted {
            assert_eq!(list.origins().len(), 1);
        }
    }
}

/// A chain through many loads of one block and through many blocks reads each block once.
#[test]
fn a_list_costs_what_the_code_has_and_not_its_square() {
    for blocks in [false, true] {
        let work = [50usize, 100, 200].map(|count| {
            let mut code = Vec::new();
            for _ in 0..count {
                code.extend([0x8b, 0x40, 4]); // mov eax, [eax+4]
                if blocks {
                    code.extend([0x85, 0xc0, 0x74, 0x00]); // test eax, eax; jz to the next one
                }
            }
            let end = CALLER + code.len() as u32;
            code.push(0xc3);
            let mut pe = Pe::new();
            pe.export("@Unit@Chain$qqrv", CALLER);
            pe.code(CALLER, &code);
            let query = of(CALLER, Point::Before(va(end)), EAX);
            let (found, _, stats) = lists(&pe.build(), &[query], |_| true);
            let list = found[0].2.as_ref().unwrap();
            assert_eq!(list.origins().len(), count + 1);
            assert_eq!(stats.origins, count as u64 + 1);
            stats.close_work
        });
        let [first, second] = [work[1] - work[0], work[2] - work[1]];
        // Twice, with one more step in each search.
        assert!(second < 2 * first + first / 3, "{blocks} {work:?}");
    }
}

/// The lists come by function, whatever the order and the repetition of the questions, with a
/// cause for a point or a function without one.
#[test]
fn the_lists_come_by_function_with_the_cause_of_each_point() {
    let data = image_with(false);
    let mut queries = vec![
        of(LOOP, Point::Before(va(LOOP + 8)), ECX),
        of(CALLER, Point::Before(va(0x1102)), EAX),
        of(WEAK, Point::Before(va(WEAK)), EAX),
        of(CALLER, Point::Before(va(0x110e)), EAX),
        of(CALLER, Point::Before(va(CALLER)), 9),
        of(CALLER, Point::Before(va(0x110e)), EAX),
        of(0x4010, Point::Before(va(0x4010)), EAX),
    ];
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut seen = Vec::new();
    for _ in 0..queries.len() {
        let mut reader = keep(|_| true);
        analysis.traces(&queries, &mut reader).unwrap();
        let shown: Vec<_> = reader
            .lists
            .iter()
            .map(|(function, queries, list)| format!("{function:?} {queries:?} {list:?}"))
            .collect();
        seen.push(shown);
        for (function, asked, list) in &reader.lists {
            assert!(asked.iter().all(|query| query.function == *function));
            for (at, query) in asked.iter().enumerate() {
                let answer = analysis.definitions(&[*query]).unwrap().answers[0];
                match (list, answer.evidence()) {
                    (Ok(list), DefEvidence::NotAnalyzed(why)) => {
                        assert_eq!(list.asked()[at], Err(Refusal::NotAnalyzed(why)));
                    }
                    (Ok(list), _) => same(list.asked()[at].unwrap().read, &answer),
                    (Err(Refusal::Degraded(cause)), DefEvidence::Degraded(own)) => {
                        assert_eq!(*cause, own);
                    }
                    (Err(Refusal::NotAnalyzed(why)), DefEvidence::NotAnalyzed(own)) => {
                        assert_eq!(*why, own);
                    }
                    other => panic!("{query:?} {other:?}"),
                }
            }
        }
        queries.rotate_left(1);
    }
    assert_eq!(seen[0].len(), 4);
    assert!(seen.iter().all(|other| *other == seen[0]));
}

/// With any quota a function has the whole list or none, with a cause.
#[test]
fn a_quota_never_shortens_a_list() {
    let data = walking();
    let queries = [EAX, ECX].map(|r| of(CALLER, Point::Before(va(CALLER + 28)), r));
    let full = list(&data, &queries);
    let run = |limits: CfgLimits, memory: u64| {
        let mut budget = Budget::new(Limits {
            memory_bytes: memory,
            ..generous()
        });
        let view = PeView::parse(&data, &mut budget).ok()?;
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        let mut reader = keep(|_| true);
        analysis.traces(&queries, &mut reader).ok()?;
        Some(reader.lists.remove(0).2)
    };
    let session = |work| CfgLimits {
        session_work: work,
        ..CfgLimits::default()
    };
    let all = generous().memory_bytes;
    let runs = (0..1500)
        .map(|step| (session(step * 10), all))
        .chain((0..1500).map(|step| (CfgLimits::default(), step * 64)));
    let (mut whole, mut refused) = (0, 0);
    for (limits, memory) in runs {
        match run(limits, memory) {
            Some(Ok(list)) => {
                assert_eq!(list.origins(), full.origins());
                assert_eq!(list.asked(), full.asked());
                whole += 1;
            }
            Some(Err(Refusal::Incomplete(_))) => refused += 1,
            Some(Err(other)) => panic!("{other:?}"),
            None => {}
        }
    }
    assert!(whole > 10 && refused > 10, "{whole} {refused}");
}
