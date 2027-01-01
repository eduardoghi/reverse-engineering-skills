#![forbid(unsafe_code)]
//! Functions whose code shows the contrary of what the dataflow takes for granted, that a handler
//! receives the EBP and has the code that the function put in the record of its frame, and that a
//! callee does not change what it receives no address of.

use bpl_xref::analysis::Analysis;
use bpl_xref::cfg::CfgResource;
use bpl_xref::dataflow::{DegradeCause, EBP, EBX, ECX, ESI, Gpr, Hypothesis, HypothesisSet};
use bpl_xref::locate::Exhaustion;
use bpl_xref::values::{Evidence, Location, Point, Value, ValueAnswer, ValueQuery};
use bpl_xref::{Budget, PeView, Va};

#[path = "support/constructor_images.rs"]
mod constructor_images;
#[path = "support/locate_images.rs"]
mod locate_images;

use constructor_images::{Code, opens_a_frame};
use locate_images::{BASE, DATA_RVA, Pe, TEXT_RVA};

/// A variable of the program.
const VARIABLE: [u8; 4] = ((BASE as u32) + DATA_RVA + 0x40).to_le_bytes();

/// What the file says that `reg` has before `place`, in the function at `start`. The other routines
/// return at once, but for `changes`, which leaves another EBP, for `other`, which reads what it
/// receives, and for `far`, which goes on elsewhere.
fn ask(code: &mut Code, place: &str, reg: Gpr) -> ValueAnswer {
    let [answer] = ask_each(code, [&[("start", place, reg)]]);
    answer
}

/// What the file says of the last one of each list, when one session is asked for the lists of
/// `requests` one after the other. Each one is a function, a place of it and a register.
fn ask_each<const N: usize>(
    code: &mut Code,
    requests: [&[(&str, &str, Gpr)]; N],
) -> [ValueAnswer; N] {
    // lea ebp, [esp]; ret
    code.align().place("changes");
    code.put(&[0x8d, 0x2c, 0x24, 0xc3]);
    let names = [
        ("@System@@HandleAnyException$qqrv", "any"),
        ("@System@@HandleFinally$qqrv", "finally"),
        ("@System@@TryFinallyExit$qqrv", "exit"),
        ("@Unit1@Other$qqrv", "other"),
        ("@Unit1@Idle$qqrv", "idle"),
        ("@Unit1@Far$qqrv", "far"),
    ];
    for (_, place) in names {
        code.align().place(place);
        if place == "other" {
            // test eax, edx; test ecx, ecx
            code.put(&[0x85, 0xd0, 0x85, 0xc9]);
        } else if place == "far" {
            // jmp [eax]
            code.put(&[0xff, 0x20]);
        }
        code.put(&[0xc3]);
    }
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &code.bytes());
    pe.export("@Unit1@Start$qqrv", code.at("start"));
    for (name, place) in names {
        pe.export(name, code.at(place));
    }
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let va = |place| Va(BASE + u64::from(code.at(place)));
    requests.map(|request| {
        let queries = request.iter().map(|&(function, place, reg)| ValueQuery {
            function: va(function),
            point: Point::Before(va(place)),
            location: Location::Reg(reg),
        });
        let queries: Vec<ValueQuery> = queries.collect();
        analysis.values(&queries).unwrap().answers.pop().unwrap()
    })
}

/// A function with EBP as its frame and a record 36 bytes below it, with the handler at
/// `[ebp-32]` and the EBP that it keeps at `[ebp-28]`. `body` runs while it is linked.
fn guarded(body: impl FnOnce(&mut Code)) -> Code {
    guarded_after(|_| {}, body)
}

/// The same, with `before` ahead of the opening of the record.
fn guarded_after(before: impl FnOnce(&mut Code), body: impl FnOnce(&mut Code)) -> Code {
    let mut code = Code::default();
    guard(&mut code, before, body);
    code
}

/// Puts it in `code`.
fn guard(code: &mut Code, before: impl FnOnce(&mut Code), body: impl FnOnce(&mut Code)) {
    // push ebp; mov ebp, esp; sub esp, 24
    code.place("start");
    code.put(&[0x55, 0x8b, 0xec, 0x83, 0xec, 0x18]);
    before(code);
    opens_a_frame(code, "handler");
    body(code);
    // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; jmp next
    code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
    code.short(0xeb, "next");
    code.place("handler")
        .jump("any")
        .place("handled")
        .put(&[0x90]);
    // mov esp, ebp; pop ebp; ret
    code.place("next").put(&[0x8b, 0xe5, 0x5d, 0xc3]);
}

/// The answer about EBP, `None` for one that says nothing of it, as when another EBP replaces it.
fn frame(answer: ValueAnswer) -> Option<ValueAnswer> {
    match answer.evidence() {
        Evidence::Proven { hypotheses, .. } => {
            if matches!(answer.hint(), Some((Value::Top(_), ..))) {
                return None;
            }
            assert!(hypotheses.contains(Hypothesis::EbpHandler), "{answer:?}");
            let frame = Value::FrameAddr {
                frame: 0,
                entry: -4,
            };
            assert_eq!(answer.hint().map(|(value, ..)| value), Some(&frame));
            Some(answer)
        }
        // A push of the same handler replaces it too, and a write through an address of the frame
        // that comes from a variable may.
        Evidence::Degraded(DegradeCause::HandlerReplaced(_) | DegradeCause::FrameLost) => None,
        Evidence::Degraded(_) => panic!("{answer:?}"),
        _ => None,
    }
}

type Body = (&'static str, fn(&mut Code));

/// Ways to write over the EBP of the record.
const OTHER_FRAME: [Body; 10] = [
    // lea ecx, [esp+4]; mov [esp+8], ecx
    ("by ESP", |code| {
        code.put(&[0x8d, 0x4c, 0x24, 4, 0x89, 0x4c, 0x24, 8]);
    }),
    // mov ecx, esp; mov [ecx+8], ecx
    ("by a copy of ESP", |code| {
        code.put(&[0x8b, 0xcc, 0x89, 0x49, 8]);
    }),
    // mov [ebp-28], eax
    ("by EBP", |code| {
        code.put(&[0x89, 0x45, 0xe4]);
    }),
    // mov byte ptr [ebp-25], 0
    ("one byte", |code| {
        code.put(&[0xc6, 0x45, 0xe7, 0]);
    }),
    // sub dword ptr [esp+8], 40
    ("in the memory", |code| {
        code.put(&[0x83, 0x6c, 0x24, 8, 40]);
    }),
    // mov ecx, fs:[0]; mov [ecx+8], eax
    ("by the record of fs:[0]", |code| {
        code.put(&[0x64, 0x8b, 0x0d, 0, 0, 0, 0, 0x89, 0x41, 8]);
    }),
    // mov [variable], esp; mov ecx, [variable]; mov [ecx+8], eax
    ("by an address from the memory", |code| {
        code.put(&[0x89, 0x25]).put(&VARIABLE);
        code.put(&[0x8b, 0x0d]).put(&VARIABLE);
        code.put(&[0x89, 0x41, 8]);
    }),
    // pop eax; pop ecx; pop edx; push eax; push ecx; push eax
    ("by push", |code| {
        code.put(&[0x58, 0x59, 0x5a, 0x50, 0x51, 0x50]);
    }),
    // pop eax; pop ecx; pop dword ptr [variable]; push dword ptr [variable]; push ecx; push eax
    ("by a push from the memory", |code| {
        code.put(&[0x58, 0x59, 0x8f, 0x05]).put(&VARIABLE);
        code.put(&[0xff, 0x35]).put(&VARIABLE).put(&[0x51, 0x50]);
    }),
    // xchg [esp+8], eax
    ("by xchg", |code| {
        code.put(&[0x87, 0x44, 0x24, 8]);
    }),
];

/// Code that leaves the EBP of the record as it was.
const SAME_FRAME: [Body; 6] = [
    ("nothing", |_| {}),
    // mov [esp+8], ebp
    ("the same EBP", |code| {
        code.put(&[0x89, 0x6c, 0x24, 8]);
    }),
    // mov [ebp-24], eax; mov [ebp-40], eax
    ("the words around it", |code| {
        code.put(&[0x89, 0x45, 0xe8, 0x89, 0x45, 0xd8]);
    }),
    // mov ebp, 5
    ("another EBP in the register", |code| {
        code.put(&[0xbd, 5, 0, 0, 0]);
    }),
    // mov ecx, [variable]; mov [ecx+8], eax
    ("a pointer that nothing gave", |code| {
        code.put(&[0x8b, 0x0d]).put(&VARIABLE);
        code.put(&[0x89, 0x41, 8]);
    }),
    // push eax; push eax; pop eax; pop eax
    ("pushes below it", |code| {
        code.put(&[0x50, 0x50, 0x58, 0x58]);
    }),
];

/// A handler has no EBP once the function writes another one in its record.
#[test]
fn a_handler_does_not_get_an_ebp_that_the_code_replaces() {
    for (name, body) in OTHER_FRAME {
        let answer = ask(&mut guarded(body), "handled", EBP);
        assert_eq!(frame(answer), None, "{name}");
    }
    for (name, body) in SAME_FRAME {
        let answer = ask(&mut guarded(body), "handled", EBP);
        assert!(frame(answer).is_some(), "{name}: {answer:?}");
    }
}

/// The writes before the record is linked and after it is taken out are none of it.
#[test]
fn only_the_writes_while_a_record_is_linked_change_it() {
    let mut code = Code::default();
    // push ebp; mov ebp, esp; sub esp, 24; mov [ebp-28], eax; mov [ebp-32], eax
    code.place("start");
    code.put(&[0x55, 0x8b, 0xec, 0x83, 0xec, 0x18]);
    code.put(&[0x89, 0x45, 0xe4, 0x89, 0x45, 0xe0]);
    opens_a_frame(&mut code, "handler");
    // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; push eax; push eax; jmp next
    code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10, 0x50, 0x50]);
    code.short(0xeb, "next");
    code.place("handler")
        .jump("any")
        .place("handled")
        .put(&[0x90]);
    code.place("next").put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    assert!(frame(ask(&mut code, "handled", EBP)).is_some());
}

/// A function that writes another handler in the record has none in its flow for it.
#[test]
fn a_handler_that_the_code_replaces_refuses_the_function() {
    let replaced = Evidence::Degraded(DegradeCause::HandlerReplaced(HypothesisSet::EMPTY));
    let cases: [Body; 4] = [
        // mov [esp+4], eax
        ("by ESP", |code| {
            code.put(&[0x89, 0x44, 0x24, 4]);
        }),
        // mov byte ptr [ebp-29], 0
        ("one byte", |code| {
            code.put(&[0xc6, 0x45, 0xe3, 0]);
        }),
        // mov ecx, fs:[0]; mov [ecx+4], eax
        ("by the record of fs:[0]", |code| {
            code.put(&[0x64, 0x8b, 0x0d, 0, 0, 0, 0, 0x89, 0x41, 4]);
        }),
        // pop eax; pop ecx; push eax; push eax
        ("by push", |code| {
            code.put(&[0x58, 0x59, 0x50, 0x50]);
        }),
    ];
    for (name, body) in cases {
        for place in ["handled", "next"] {
            let answer = ask(&mut guarded(body), place, EBP);
            assert_eq!(answer.evidence(), replaced, "{name}");
        }
    }
}

/// After a call whose count of arguments is supposed, the record and what goes over it by ESP are in
/// the same place under that hypothesis, and the answer says it.
#[test]
fn a_write_under_the_hypothesis_of_the_record_changes_it() {
    fn far(code: &mut Code) {
        code.call("far");
    }
    // lea ebx, [ebp-24], right after the record, or lea ebx, [esp] once it is there
    const BEFORE: &[u8] = &[0x8d, 0x5d, 0xe8];
    const AFTER: &[u8] = &[0x8d, 0x1c, 0x24];
    // mov [esp+4], eax; mov [ebx+4], eax
    const BY_ESP: &[u8] = &[0x89, 0x44, 0x24, 4];
    const BY_EBX: &[u8] = &[0x89, 0x43, 4];
    let cases: [(&str, Code, bool); 8] = [
        (
            "both after the call",
            guarded_after(far, |code| {
                code.put(BY_ESP);
            }),
            true,
        ),
        (
            "a call after the record",
            guarded(|code| {
                code.call("far").put(BY_ESP);
            }),
            true,
        ),
        (
            "a register from after the record",
            guarded_after(far, |code| {
                code.put(AFTER).put(BY_EBX);
            }),
            true,
        ),
        (
            "a register from before the call",
            guarded_after(
                |code| {
                    code.put(BEFORE).call("far");
                },
                |code| {
                    // mov [ebx-8], eax
                    code.put(&[0x89, 0x43, 0xf8]);
                },
            ),
            true,
        ),
        (
            "a call after the register",
            guarded(|code| {
                code.put(AFTER).call("far").put(BY_EBX);
            }),
            true,
        ),
        (
            "a register from another block",
            guarded_after(far, |code| {
                // jmp to the next one
                code.put(AFTER).put(&[0xeb, 0]).put(BY_EBX);
            }),
            true,
        ),
        (
            "the same handler",
            guarded_after(far, |code| {
                // mov dword ptr [esp+4], handler
                code.address(&[0xc7, 0x44, 0x24, 4], "handler");
            }),
            false,
        ),
        (
            "the words around the record",
            guarded_after(far, |code| {
                // mov [esp-4], eax; mov [esp+12], eax
                code.put(&[0x89, 0x44, 0x24, 0xfc, 0x89, 0x44, 0x24, 12]);
            }),
            false,
        ),
    ];
    for (name, mut code, replaced) in cases {
        let answer = ask(&mut code, "handled", EBP);
        if let Evidence::Degraded(DegradeCause::HandlerReplaced(under)) = answer.evidence() {
            assert!(
                replaced && under.contains(Hypothesis::AbiAssumed),
                "{name} {under:?}"
            );
        } else {
            assert!(!replaced && frame(answer).is_some(), "{name}");
        }
    }
    // mov [esp+8], eax, and the handler gets an EBP that is not known
    let mut code = guarded_after(far, |code| {
        code.put(&[0x89, 0x44, 0x24, 8]);
    });
    assert!(frame(ask(&mut code, "handled", EBP)).is_none());
}

/// Two records, and the write is over the EBP of the outer one, by EBP, or of the inner one, by the
/// record that `fs:[0]` has.
#[test]
fn a_write_changes_the_record_that_it_reaches() {
    let nested = |write: &'static [u8]| {
        guarded(|code| {
            opens_a_frame(code, "inner");
            code.put(write);
            code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
            code.short(0xeb, "between");
            code.place("inner").jump("any").place("caught").put(&[0x90]);
            code.place("between");
        })
    };
    let kept = |write| {
        ["handled", "caught"].map(|place| frame(ask(&mut nested(write), place, EBP)).is_some())
    };
    assert_eq!(kept(&[0x90]), [true, true]);
    // mov [ebp-28], eax
    assert_eq!(kept(&[0x89, 0x45, 0xe4]), [false, true]);
    // mov ecx, fs:[0]; mov [ecx+8], eax
    let first = &[0x64, 0x8b, 0x0d, 0, 0, 0, 0, 0x89, 0x41, 8];
    assert_eq!(kept(first), [true, false]);
}

/// A try/finally inside another, with `inside` while both are linked, `caught` in the handler of the
/// inner one and `after` where both of its ways come together.
fn two(inside: &[u8], caught: &[u8], after: &[u8]) -> Code {
    guarded(|code| {
        opens_a_frame(code, "inner");
        code.put(inside);
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
        code.short(0xeb, "between");
        code.place("inner").jump("any").place("caught").put(caught);
        code.place("between").put(after);
    })
}

/// A write by an index changes each of two records where it may go, also when some of its places are of
/// none of them. One whose places are all of none leaves both as they were.
#[test]
fn a_write_at_one_of_many_places_changes_one_of_two_records() {
    // and ecx, 3; mov [esp+4*ecx+at], eax
    let write = |at: u8| [0x83, 0xe1, 3, 0x89, 0x44, 0x8c, at];
    let replaced = Evidence::Degraded(DegradeCause::HandlerReplaced(HypothesisSet::EMPTY));
    for at in [0xfc, 0, 4, 8, 12] {
        let answer = ask(&mut two(&write(at), &[0x90], &[]), "handled", EBP);
        assert_eq!(answer.evidence(), replaced, "{at}");
    }
    for at in [0xf0, 24] {
        let answer = ask(&mut two(&write(at), &[0x90], &[]), "handled", EBP);
        assert!(frame(answer).is_some(), "{at}: {answer:?}");
    }
    // The inner one no longer counts after it is closed.
    let closed = |mask: u8, at: u8| {
        guarded(|code| {
            opens_a_frame(code, "inner");
            code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
            // sub esp, 12; and ebx, mask; mov [esp+4*ebx+at], eax; add esp, 12
            code.put(&[0x83, 0xec, 12, 0x83, 0xe3, mask, 0x89, 0x44, 0x9c, at]);
            code.put(&[0x83, 0xc4, 12]).short(0xeb, "between");
            code.place("inner").jump("any").place("caught").put(&[0x90]);
            code.place("between").put(&[0x90]);
        })
    };
    for (mask, at) in [(1, 12), (3, 8)] {
        let answer = ask(&mut closed(mask, at), "handled", EBP);
        assert_eq!(answer.evidence(), replaced, "{mask} {at}");
    }
    for (mask, at) in [(1, 0), (1, 4)] {
        let answer = ask(&mut closed(mask, at), "handled", EBP);
        assert!(frame(answer).is_some(), "{mask} {at}: {answer:?}");
    }
    let apart = |at: u8| {
        guarded(|code| {
            // push eax
            code.put(&[0x50]);
            opens_a_frame(code, "inner");
            code.put(&write(at));
            code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
            code.short(0xeb, "between");
            code.place("inner").jump("any").place("caught");
            // pop eax
            code.place("between").put(&[0x58]);
        })
    };
    for at in [4, 8] {
        let answer = ask(&mut apart(at), "handled", EBP);
        assert_eq!(answer.evidence(), replaced, "{at}");
    }
    let answer = ask(&mut apart(0xf0), "handled", EBP);
    assert!(frame(answer).is_some(), "{answer:?}");
}

/// After the handler of the inner record, the frame rests on `ebp-handler`, and a write by it goes over
/// the outer one. The link of the inner one is the only way to the handler of the outer one.
#[test]
fn a_write_over_a_record_outside_another_changes_it() {
    // mov [ebp-32], eax
    const OUTER: &[u8] = &[0x89, 0x45, 0xe0];
    let handler = HypothesisSet::of(Hypothesis::EbpHandler);
    let cases: [(&str, Code, HypothesisSet); 5] = [
        ("after the inner one", two(&[], &[0x90], OUTER), handler),
        ("in the handler", two(&[], OUTER, &[]), handler),
        (
            "by a copy of EBP",
            // lea ecx, [ebp-36]; mov [ecx+4], eax
            two(&[], &[0x8d, 0x4d, 0xdc, 0x89, 0x41, 4], &[]),
            handler,
        ),
        (
            // mov [esp], eax
            "the link of the inner one",
            two(&[0x89, 0x04, 0x24], &[0x90], &[]),
            HypothesisSet::EMPTY,
        ),
        (
            // pop eax; push 0
            "the link of the inner one by a push",
            two(&[0x58, 0x6a, 0], &[0x90], &[]),
            HypothesisSet::EMPTY,
        ),
    ];
    for (name, mut code, under) in cases {
        let answer = ask(&mut code, "handled", EBP);
        let expected = Evidence::Degraded(DegradeCause::HandlerReplaced(under));
        assert_eq!(answer.evidence(), expected, "{name}");
    }
    // mov [ebp-24], eax, next to the outer one, and mov [ebp-48], eax, where the inner one was
    let around = &[0x89, 0x45, 0xe8, 0x89, 0x45, 0xd0];
    let honest = [
        two(&[], &[0x90], &[]),
        two(&[], &[0x90], around),
        // mov [ebp-28], ebp, the same EBP in the outer one
        two(&[], &[0x90], &[0x89, 0x6d, 0xe4]),
        two(&[], around, &[]),
    ];
    for mut code in honest {
        for place in ["handled", "caught"] {
            assert!(frame(ask(&mut code.clone(), place, EBP)).is_some());
        }
        ask(&mut code, "next", EBP);
    }
}

/// A register that keeps the number of the handler over a call only by the convention may have another.
#[test]
fn a_number_that_is_the_same_under_a_hypothesis_replaces_the_handler() {
    let of = |between: fn(&mut Code)| {
        let mut code = guarded_after(
            |code| {
                // mov ebx, handler
                between(code.address(&[0xbb], "handler"));
            },
            |code| {
                // mov [esp+4], ebx
                code.put(&[0x89, 0x5c, 0x24, 4]);
            },
        );
        ask(&mut code, "handled", EBP)
    };
    assert!(frame(of(|_| {})).is_some());
    let answer = of(|code| {
        code.call("far");
    });
    let replaced = matches!(
        answer.evidence(),
        Evidence::Degraded(DegradeCause::HandlerReplaced(_))
    );
    assert!(replaced, "{answer:?}");
}

/// Writes that may start at more than one place, or whose address the dataflow does not follow, are over
/// the record when one of the places that the code shows is there.
#[test]
fn a_write_at_one_of_many_places_changes_the_record() {
    let over: [Body; 18] = [
        // mov edi, esp; mov ecx, 2; rep movsd
        ("rep movsd", |code| {
            code.put(&[0x8b, 0xfc, 0xb9, 2, 0, 0, 0, 0xf3, 0xa5]);
        }),
        // mov edi, esp; mov ecx, 5; rep stosb
        ("rep stosb", |code| {
            code.put(&[0x8b, 0xfc, 0xb9, 5, 0, 0, 0, 0xf3, 0xaa]);
        }),
        // sub esp, 8; mov edi, esp; mov ecx, 2; rep stosd; stosd; stosd; add esp, 8
        ("after a rep", |code| {
            code.put(&[0x83, 0xec, 8, 0x8b, 0xfc, 0xb9, 2, 0, 0, 0]);
            code.put(&[0xf3, 0xab, 0xab, 0xab, 0x83, 0xc4, 8]);
        }),
        // mov edi, esp; movsd; movsd
        ("two movsd", |code| {
            code.put(&[0x8b, 0xfc, 0xa5, 0xa5]);
        }),
        // mov edi, esp; movsb; mov byte ptr [edi+3], 0
        ("from the end of a movsb", |code| {
            code.put(&[0x8b, 0xfc, 0xa4, 0xc6, 0x47, 3, 0]);
        }),
        // and ecx, 1; mov [esp+4*ecx], eax
        ("an index over ESP", |code| {
            code.put(&[0x83, 0xe1, 1, 0x89, 0x04, 0x8c]);
        }),
        // sub esp, 8; mov edi, esp; mov ecx, 4; rep movsd; add esp, 8
        ("rep movsd from below it", |code| {
            code.put(&[0x83, 0xec, 8, 0x8b, 0xfc, 0xb9, 4, 0, 0, 0]);
            code.put(&[0xf3, 0xa5, 0x83, 0xc4, 8]);
        }),
        // sub esp, 8; mov edi, esp; mov ecx, 5; rep movsw; add esp, 8
        ("rep movsw from below it", |code| {
            code.put(&[0x83, 0xec, 8, 0x8b, 0xfc, 0xb9, 5, 0, 0, 0]);
            code.put(&[0x66, 0xf3, 0xa5, 0x83, 0xc4, 8]);
        }),
        // and ecx, 1; mov [esp+4*ecx+4], eax
        ("an index up to its end", |code| {
            code.put(&[0x83, 0xe1, 1, 0x89, 0x44, 0x8c, 4]);
        }),
        // and ecx, 1; mov [ebp+4*ecx-36], eax
        ("an index over EBP", |code| {
            code.put(&[0x83, 0xe1, 1, 0x89, 0x44, 0x8d, 0xdc]);
        }),
        // and ecx, 7; mov byte ptr [ecx+ebp-36], 0
        ("an index as the base", |code| {
            code.put(&[0x83, 0xe1, 7, 0xc6, 0x44, 0x29, 0xdc, 0]);
        }),
        // mov [variable], esp; call idle; mov ecx, [variable]; mov [ecx+4], eax
        ("a variable over a call", |code| {
            code.put(&[0x89, 0x25]).put(&VARIABLE).call("idle");
            code.put(&[0x8b, 0x0d]).put(&VARIABLE);
            code.put(&[0x89, 0x41, 4]);
        }),
        // and ecx, 1; mov [esp+4*ecx-4], eax
        ("an index that may be below it", |code| {
            code.put(&[0x83, 0xe1, 1, 0x89, 0x44, 0x8c, 0xfc]);
        }),
        // and ecx, 3; mov [esp+4*ecx], eax
        ("an index of more places than it has", |code| {
            code.put(&[0x83, 0xe1, 3, 0x89, 0x04, 0x8c]);
        }),
        // sub esp, 128; xor eax, eax; mov al, cl; inc dword ptr [esp+4*eax-132]; add esp, 128, as
        // for an array whose first index is 65
        ("an array that does not start at 0", |code| {
            code.put(&[0x81, 0xec, 0x80, 0, 0, 0, 0x33, 0xc0, 0x8a, 0xc1]);
            code.put(&[0xff, 0x84, 0x84, 0x7c, 0xff, 0xff, 0xff]);
            code.put(&[0x81, 0xc4, 0x80, 0, 0, 0]);
        }),
        // mov [variable], ebp; cmp dword ptr [variable], 0; je past mov [variable], esp;
        // mov ecx, [variable]; mov [ecx+4], eax
        ("a variable with two places", |code| {
            code.put(&[0x89, 0x2d]).put(&VARIABLE);
            code.put(&[0x83, 0x3d]).put(&VARIABLE).put(&[0]);
            code.short(0x74, "past").put(&[0x89, 0x25]).put(&VARIABLE);
            code.place("past").put(&[0x8b, 0x0d]).put(&VARIABLE);
            code.put(&[0x89, 0x41, 4]);
        }),
        // The same with the two addresses in the other order.
        ("a variable with two places, the other way", |code| {
            code.put(&[0x89, 0x25]).put(&VARIABLE);
            code.put(&[0x83, 0x3d]).put(&VARIABLE).put(&[0]);
            code.short(0x74, "past").put(&[0x89, 0x2d]).put(&VARIABLE);
            code.place("past").put(&[0x8b, 0x0d]).put(&VARIABLE);
            code.put(&[0x89, 0x41, 4]);
        }),
        // and ecx, -4; mov [esp+ecx], eax
        ("an index of no range", |code| {
            code.put(&[0x83, 0xe1, 0xfc, 0x89, 0x04, 0x0c]);
        }),
    ];
    let replaced = Evidence::Degraded(DegradeCause::HandlerReplaced(HypothesisSet::EMPTY));
    for (name, body) in over {
        let answer = ask(&mut guarded(body), "handled", EBP);
        assert_eq!(answer.evidence(), replaced, "{name}");
    }
    // and ecx, 1; mov [esp+4*ecx+8], eax, over the EBP that the record keeps and what is above it
    let mut code = guarded(|code| {
        code.put(&[0x83, 0xe1, 1, 0x89, 0x44, 0x8c, 8]);
    });
    let answer = ask(&mut code, "handled", EBP);
    assert!(frame(answer).is_none(), "{answer:?}");
    let around: [Body; 11] = [
        // sub esp, 8; mov edi, esp; mov ecx, 2; rep stosd; add esp, 8
        ("rep stosd that ends at it", |code| {
            code.put(&[0x83, 0xec, 8, 0x8b, 0xfc, 0xb9, 2, 0, 0, 0]);
            code.put(&[0xf3, 0xab, 0x83, 0xc4, 8]);
        }),
        // sub esp, 8; mov edi, esp; mov ecx, 8; rep stosb; add esp, 8
        ("rep stosb that ends at it", |code| {
            code.put(&[0x83, 0xec, 8, 0x8b, 0xfc, 0xb9, 8, 0, 0, 0]);
            code.put(&[0xf3, 0xaa, 0x83, 0xc4, 8]);
        }),
        // sub esp, 8; mov edi, esp; mov ecx, 4; rep movsw; add esp, 8
        ("rep movsw that ends at it", |code| {
            code.put(&[0x83, 0xec, 8, 0x8b, 0xfc, 0xb9, 4, 0, 0, 0]);
            code.put(&[0x66, 0xf3, 0xa5, 0x83, 0xc4, 8]);
        }),
        // sub esp, 8; mov edi, esp; movsd; movsd; add esp, 8
        ("two movsd that end at it", |code| {
            code.put(&[0x83, 0xec, 8, 0x8b, 0xfc, 0xa5, 0xa5, 0x83, 0xc4, 8]);
        }),
        // lea edi, [esp-4]; movsd; mov edi, [variable]; movsd
        ("another EDI", |code| {
            code.put(&[0x8d, 0x7c, 0x24, 0xfc, 0xa5, 0x8b, 0x3d])
                .put(&VARIABLE);
            code.put(&[0xa5]);
        }),
        // lea edi, [esp-4]; movsd; test eax, eax; mov [eax+4], ecx
        ("another base", |code| {
            code.put(&[0x8d, 0x7c, 0x24, 0xfc, 0xa5]);
            code.put(&[0x85, 0xc0, 0x89, 0x48, 4]);
        }),
        // sub esp, 8; and ecx, 1; mov [esp+4*ecx], eax; add esp, 8
        ("an index below it", |code| {
            code.put(&[0x83, 0xec, 8, 0x83, 0xe1, 1]);
            code.put(&[0x89, 0x04, 0x8c, 0x83, 0xc4, 8]);
        }),
        // and ecx, 1; mov [esp+4*ecx+12], eax
        ("an index above it", |code| {
            code.put(&[0x83, 0xe1, 1, 0x89, 0x44, 0x8c, 12]);
        }),
        // and ecx, 1; or ecx, 4; mov [esp+4*ecx-4], eax
        ("an index that is never low", |code| {
            code.put(&[0x83, 0xe1, 1, 0x83, 0xc9, 4, 0x89, 0x44, 0x8c, 0xfc]);
        }),
        // and ecx, 7; bts [esp-32], ecx, whose first dword is below
        ("a bit below it", |code| {
            code.put(&[0x83, 0xe1, 7, 0x0f, 0xab, 0x4c, 0x24, 0xe0]);
        }),
        // sub esp, 128; xor eax, eax; mov al, cl; and eax, 31; inc dword ptr [esp+4*eax];
        // add esp, 128
        ("an array whose index the code bounds", |code| {
            code.put(&[0x81, 0xec, 0x80, 0, 0, 0, 0x33, 0xc0, 0x8a, 0xc1]);
            code.put(&[0x83, 0xe0, 31, 0xff, 0x04, 0x84]);
            code.put(&[0x81, 0xc4, 0x80, 0, 0, 0]);
        }),
    ];
    for (name, body) in around {
        let answer = ask(&mut guarded(body), "handled", EBP);
        assert!(frame(answer).is_some(), "{name}: {answer:?}");
    }
}

/// What the function has in a variable where it puts an address of its frame may be that address or
/// another one, so a write through it may be over the record.
#[test]
fn a_write_by_an_address_of_the_frame_from_a_variable_refuses_the_function() {
    let cases: [Body; 2] = [
        // mov [variable], ebp; mov ecx, [variable]; mov [ecx+8], eax
        ("a pointer to another place", |code| {
            code.put(&[0x89, 0x2d]).put(&VARIABLE);
            code.put(&[0x8b, 0x0d]).put(&VARIABLE);
            code.put(&[0x89, 0x41, 8]);
        }),
        // mov [variable], ebp; call idle; mov ecx, [variable]; mov [ecx-4], eax
        ("a variable with another place", |code| {
            code.put(&[0x89, 0x2d]).put(&VARIABLE).call("idle");
            code.put(&[0x8b, 0x0d]).put(&VARIABLE);
            code.put(&[0x89, 0x41, 0xfc]);
        }),
    ];
    for (name, body) in cases {
        let answer = ask(&mut guarded(body), "handled", EBP);
        let lost = Evidence::Degraded(DegradeCause::FrameLost);
        assert_eq!(answer.evidence(), lost, "{name}");
    }
}

/// On one of the paths `fs:[0]` has the record of the function, and on the other that of a caller.
#[test]
fn a_write_by_a_record_of_some_paths_changes_it() {
    let of = |at: u8| {
        let mut code = Code::default();
        // push ebp; mov ebp, esp; sub esp, 24; cmp dword ptr [variable], 0; je without
        code.place("start")
            .put(&[0x55, 0x8b, 0xec, 0x83, 0xec, 0x18]);
        code.put(&[0x83, 0x3d]).put(&VARIABLE).put(&[0]);
        code.short(0x74, "without");
        opens_a_frame(&mut code, "handler");
        code.short(0xeb, "together");
        // push ebp; push 0; push 0
        code.place("without").put(&[0x55, 0x6a, 0, 0x6a, 0]);
        // mov ecx, fs:[0]; mov [ecx+at], eax
        code.place("together");
        code.put(&[0x64, 0x8b, 0x0d, 0, 0, 0, 0, 0x89, 0x41, at]);
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
        code.short(0xeb, "next");
        code.place("handler")
            .jump("any")
            .place("handled")
            .put(&[0x90]);
        code.place("next").put(&[0x8b, 0xe5, 0x5d, 0xc3]);
        ask(&mut code, "handled", EBP)
    };
    let replaced = Evidence::Degraded(DegradeCause::HandlerReplaced(HypothesisSet::EMPTY));
    assert_eq!(of(0).evidence(), replaced);
    assert_eq!(of(4).evidence(), replaced);
    assert!(frame(of(8)).is_none());
    for at in [12, 0xfc] {
        assert!(frame(of(at)).is_some(), "{at}");
    }
}

/// The names of `count` try/finally.
fn names(count: usize) -> Vec<[&'static str; 3]> {
    let name = |at| ["one", "body", "after"].map(|name| &*format!("{name} {at}").leak());
    (0..count).map(name).collect()
}

/// The link of a record in another lot than the one outside it.
#[test]
fn a_link_is_looked_at_in_every_lot() {
    let of = |write: &[u8]| {
        let mut code = guarded(|code| {
            for [handler, body, after] in names(66) {
                opens_a_frame(code, handler);
                if after == "after 65" {
                    code.put(write);
                }
                code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
                code.short(0xeb, after);
                code.place(handler).jump("any").place(body);
                code.put(&[0x90; 24]).put(&[0xeb, 0xfe]).place(after);
            }
        });
        ask(&mut code, "handled", EBP)
    };
    assert!(frame(of(&[])).is_some());
    // mov [esp], eax
    let replaced = Evidence::Degraded(DegradeCause::HandlerReplaced(HypothesisSet::EMPTY));
    assert_eq!(of(&[0x89, 0x04, 0x24]).evidence(), replaced);
}

/// Every lot is looked at with its own blocks also when the function reads `fs:[0]`, which looks at them
/// before.
#[test]
fn a_read_of_the_first_record_changes_no_lot() {
    let of = |write: &[u8]| {
        let mut code = Code::default();
        code.place("start");
        code.put(&[0x55, 0x8b, 0xec, 0x83, 0xec, 0x18]);
        for [handler, body, after] in names(66) {
            opens_a_frame(&mut code, handler);
            if after == "after 0" {
                // mov ecx, fs:[0]
                code.put(&[0x64, 0x8b, 0x0d, 0, 0, 0, 0]).put(write);
            }
            code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
            code.short(0xeb, after);
            code.place(handler).jump("any").place(body);
            code.put(&[0x90; 24]).put(&[0xeb, 0xfe]).place(after);
        }
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
        frame(ask(&mut code, "body 0", EBP)).is_some()
    };
    assert!(of(&[0x90]));
    // mov [ecx+8], eax
    assert!(!of(&[0x89, 0x41, 8]));
}

/// Many try/except one after the other, with branches in each, fit in the memory of the dataflow.
#[test]
fn many_records_fit_in_the_memory_of_a_flow() {
    let mut code = Code::default();
    code.place("start");
    code.put(&[0x55, 0x8b, 0xec, 0x83, 0xec, 0x18]);
    for [handler, _, after] in names(129) {
        opens_a_frame(&mut code, handler);
        for _ in 0..8 {
            // test ecx, ecx; je to the next
            code.put(&[0x85, 0xc9, 0x74, 0]);
        }
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
        code.short(0xeb, after);
        code.place(handler).jump("any").place(after);
    }
    code.place("next").put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    let answer = ask(&mut code, "next", EBP);
    assert!(frame(answer).is_some(), "{answer:?}");
}

/// The last one of many records, one after the other. They are looked at in lots.
#[test]
fn every_record_is_looked_at() {
    const COUNT: usize = 66;
    let names = names(COUNT);
    for changed in [0, 63, 64, COUNT - 1] {
        let mut code = Code::default();
        code.place("start");
        code.put(&[0x55, 0x8b, 0xec, 0x83, 0xec, 0x18]);
        for (at, &[handler, body, after]) in names.iter().enumerate() {
            opens_a_frame(&mut code, handler);
            if at == changed {
                // mov [esp+8], eax
                code.put(&[0x89, 0x44, 0x24, 8]);
            }
            code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
            code.short(0xeb, after);
            // The ceiling of the dataflow is by instruction, so some nop come before a jmp to itself.
            code.place(handler).jump("any").place(body);
            code.put(&[0x90; 24]).put(&[0xeb, 0xfe]).place(after);
        }
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
        for at in [changed, (changed + 1) % COUNT] {
            let answer = ask(&mut code.clone(), names[at][1], EBP);
            let text = format!("{changed} {at}: {answer:?}");
            assert_eq!(frame(answer).is_none(), at == changed, "{text}");
        }
    }
}

/// The search goes over every variable that keeps an address of the frame at every operation, and has
/// a ceiling of its own. The answer says that it ended there.
#[test]
fn a_function_that_gets_to_the_ceiling_of_the_search_is_incomplete() {
    for (count, is_complete) in [(64, true), (1_200, false)] {
        let mut code = Code::default();
        code.place("start");
        for at in 0..count {
            // mov [variable + 4 * at], esp
            let variable = u32::from_le_bytes(VARIABLE) + 4 * at;
            code.put(&[0x89, 0x25]).put(&variable.to_le_bytes());
        }
        code.place("end").put(&[0xc3]);
        let evidence = ask(&mut code, "end", EBP).evidence();
        let expected = Exhaustion::Cfg(CfgResource::Dataflow);
        let quota = evidence == Evidence::Incomplete(expected);
        assert_eq!(quota, !is_complete, "{count} {evidence:?}");
    }
}

/// `TryFinallyExit` runs the finally body with the EBP of its call.
#[test]
fn a_body_that_the_exit_runs_has_the_ebp_of_the_call() {
    let leaving = |before: &'static [u8], changes: bool| {
        let mut code = Code::default();
        code.place("start");
        code.put(&[0x55, 0x8b, 0xec, 0x83, 0xec, 0x18]);
        opens_a_frame(&mut code, "handler");
        // cmp dword ptr [variable], 0; jne stays
        code.put(&[0x83, 0x3d]).put(&VARIABLE).put(&[0]);
        code.short(0x75, "stays").put(before);
        if changes {
            code.call("changes");
        }
        code.call("exit").short(0xeb, "next");
        code.place("stays");
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
        code.address(&[0x68], "next");
        code.place("body").put(&[0x90, 0xc3]);
        code.place("handler").jump("finally").short(0xeb, "body");
        code.place("next").put(&[0x8b, 0xe5, 0x5d, 0xc3]);
        code
    };
    let kept = |before, changes| frame(ask(&mut leaving(before, changes), "body", EBP)).is_some();
    assert!(kept(&[], false));
    // push ebp; mov ebp, 5; pop ebp
    assert!(kept(&[0x55, 0xbd, 5, 0, 0, 0, 0x5d], false));
    // lea ebp, [esp]
    assert!(!kept(&[0x8d, 0x2c, 0x24], false));
    // add ebp, 4
    assert!(!kept(&[0x83, 0xc5, 4], false));
    // What the callee leaves in EBP is not known.
    assert!(!kept(&[], true));
}

/// A function that keeps 1 in EBX and has 24 bytes of locals, with `before` ahead of a call.
fn calling(before: fn(&mut Code)) -> ValueAnswer {
    let mut code = Code::default();
    // push ebp; mov ebp, esp; sub esp, 24; push ebx; push esi; mov ebx, 1
    code.place("start");
    code.put(&[0x55, 0x8b, 0xec, 0x83, 0xec, 0x18, 0x53, 0x56]);
    code.put(&[0xbb, 1, 0, 0, 0]);
    before(&mut code);
    // pop esi; pop ebx; mov esp, ebp; pop ebp; ret
    code.call("other").place("back");
    code.put(&[0x5e, 0x5b, 0x8b, 0xe5, 0x5d, 0xc3]);
    ask(&mut code, "back", EBX)
}

/// `mov [variable], esp`.
fn puts_esp(code: &mut Code) -> &mut Code {
    code.put(&[0x89, 0x25]).put(&VARIABLE)
}

/// `mov eax, [variable]`.
fn loads_it(code: &mut Code) -> &mut Code {
    code.put(&[0xa1]).put(&VARIABLE)
}

/// A callee uses an address where its return address and what it keeps go.
#[test]
fn an_address_below_the_stack_pointer_refuses_the_function() {
    let below = Evidence::Degraded(DegradeCause::ReturnsElsewhere);
    let cases: [Body; 6] = [
        ("lea eax, [esp-4]", |code| {
            code.put(&[0x8d, 0x44, 0x24, 0xfc]);
        }),
        // Code out of the convention may use it.
        ("lea esi, [esp-4]", |code| {
            code.put(&[0x8d, 0x74, 0x24, 0xfc]);
        }),
        ("lea ecx, [esp-8]", |code| {
            code.put(&[0x8d, 0x4c, 0x24, 0xf8]);
        }),
        ("lea edx, [ebp-40]", |code| {
            code.put(&[0x8d, 0x55, 0xd8]);
        }),
        // It comes back from there, and goes below ESP then.
        ("mov eax, [variable]; sub eax, 4", |code| {
            loads_it(puts_esp(code)).put(&[0x83, 0xe8, 4]);
        }),
        ("mov eax, [variable]; lea eax, [eax-4]", |code| {
            loads_it(puts_esp(code)).put(&[0x8d, 0x40, 0xfc]);
        }),
    ];
    for (name, before) in cases {
        assert_eq!(calling(before).evidence(), below, "{name}");
    }
    let cases: [Body; 11] = [
        ("nothing", |_| {}),
        // The callee may have changed the variable.
        ("mov eax, [variable] after a call; sub eax, 4", |code| {
            puts_esp(code).call("idle");
            loads_it(code).put(&[0x83, 0xe8, 4]);
        }),
        // cmp dword ptr [variable], 0; je past the call
        ("the same with a call on one of the paths", |code| {
            puts_esp(code).put(&[0x83, 0x3d]).put(&VARIABLE).put(&[0]);
            code.short(0x74, "past").call("idle").place("past");
            loads_it(code).put(&[0x83, 0xe8, 4]);
        }),
        ("lea eax, [esp]", |code| {
            code.put(&[0x8d, 0x04, 0x24]);
        }),
        ("lea ecx, [ebp-24]", |code| {
            code.put(&[0x8d, 0x4d, 0xe8]);
        }),
        (
            "mov eax, [variable]; sub eax, 4; call one that does not use it; xor eax, eax",
            |code| {
                loads_it(puts_esp(code)).put(&[0x83, 0xe8, 4]).call("idle");
                code.put(&[0x33, 0xc0]);
            },
        ),
        // Nothing says that a callee reads the variable.
        (
            "lea esi, [esp-4]; mov [variable], esi; xor esi, esi",
            |code| {
                code.put(&[0x8d, 0x74, 0x24, 0xfc, 0x89, 0x35]);
                code.put(&VARIABLE).put(&[0x33, 0xf6]);
            },
        ),
        // In the frame no callee looks for it.
        ("lea esi, [esp-4]; mov [ebp-8], esi; xor esi, esi", |code| {
            code.put(&[0x8d, 0x74, 0x24, 0xfc, 0x89, 0x75, 0xf8, 0x33, 0xf6]);
        }),
        ("mov eax, [variable]", |code| {
            loads_it(puts_esp(code));
        }),
        ("mov eax, [variable]; add eax, 4; sub eax, 4", |code| {
            loads_it(puts_esp(code)).put(&[0x83, 0xc0, 4, 0x83, 0xe8, 4]);
        }),
        // mov dword ptr [variable], 0
        ("another value in the variable", |code| {
            puts_esp(code).put(&[0xc7, 0x05]).put(&VARIABLE);
            loads_it(code.put(&[0; 4])).put(&[0x83, 0xe8, 4]);
        }),
    ];
    for (name, before) in cases {
        let answer = calling(before);
        let value = answer.hint().map(|(value, ..)| value);
        assert_eq!(value, Some(&Value::Const(1)), "{name}: {answer:?}");
    }
}

/// The function calls itself with the address of an argument of that call, writes through it and
/// uses that argument.
#[test]
fn an_argument_whose_address_a_register_gives_has_no_value() {
    // `lea edx, [esp+at]` goes before the call of the function to itself.
    let itself = |at: u8, uses: bool| {
        let mut code = Code::default();
        // push ebp; mov ebp, esp; push esi; mov dword ptr [edx], 5
        code.place("start");
        code.put(&[0x55, 0x8b, 0xec, 0x56, 0xc7, 2, 5, 0, 0, 0]);
        if uses {
            // mov esi, [ebp+8]
            code.put(&[0x8b, 0x75, 8]);
        }
        // push 1; lea edx, [esp+at]
        code.place("used").put(&[0x6a, 1, 0x8d, 0x54, 0x24, at]);
        // pop esi; pop ebp; ret 4
        code.call("start").put(&[0x5e, 0x5d, 0xc2, 4, 0]);
        let answer = ask(&mut code, "used", ESI);
        let value = answer.hint().map(|(value, ..)| value);
        !matches!(value, None | Some(Value::Top(_)))
    };
    assert!(!itself(0, true));
    assert!(itself(0, false));
    // The word above the argument, where the function keeps ESI.
    assert!(itself(4, true));
}

/// A routine leaves what it leaves whatever else was asked for. Its own analysis knows what the routines
/// that it calls do, and the proof of what it keeps supposes only the convention.
#[test]
fn a_routine_leaves_the_same_whatever_was_asked_before() {
    // `number` is `mov ebx, 7; ret`.
    let image = |middle: &dyn Fn(&mut Code), start: &dyn Fn(&mut Code)| {
        let mut code = Code::default();
        code.place("middle");
        middle(&mut code);
        code.align().place("number");
        code.put(&[0xbb, 7, 0, 0, 0, 0xc3]).align();
        start(&mut code);
        code
    };
    // push ebp; mov ebp, esp; push esi; push ebx; mov esi, 5; push 9; call middle; mov ecx, [esp]
    let plain = |code: &mut Code| {
        code.place("start");
        code.put(&[0x55, 0x8b, 0xec, 0x56, 0x53, 0xbe, 5, 0, 0, 0, 0x6a, 9]);
        code.call("middle").put(&[0x8b, 0x0c, 0x24]).place("back");
        // mov ebx, [ebp-8]; mov esi, [ebp-4]; mov esp, ebp; pop ebp; ret
        code.put(&[0x8b, 0x5d, 0xf8, 0x8b, 0x75, 0xfc]);
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    };
    // The register has the record only by the convention, which `number` does not follow.
    let replaces = |code: &mut Code| {
        // push ebp; mov ebp, esp; push ebx
        code.put(&[0x55, 0x8b, 0xec, 0x53]);
        opens_a_frame(code, "its handler");
        // mov ebx, esp; call number; mov [ebx+4], eax
        code.put(&[0x8b, 0xdc]).call("number");
        code.put(&[0x89, 0x43, 4]);
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
        code.short(0xeb, "its end");
        code.place("its handler").jump("any").place("its end");
        // mov ebx, [ebp-4]; mov esp, ebp; pop ebp; ret
        code.put(&[0x8b, 0x5d, 0xfc, 0x8b, 0xe5, 0x5d, 0xc3]);
    };
    // `idle` does not use the address, and another routine may.
    let below = |code: &mut Code| {
        loads_it(puts_esp(code)).put(&[0x83, 0xe8, 4]);
        code.call("idle").put(&[0xc3]);
    };
    // It gives back what it receives, by its argument, and is sure of its ESP at the call to itself
    // only when it knows what `idle` does.
    let changes = |code: &mut Code| {
        // push ebp; mov ebp, esp; mov [ebp+8], eax; mov dword ptr [edx], 5; mov eax, [ebp+8]
        code.put(&[0x55, 0x8b, 0xec, 0x89, 0x45, 8]);
        code.put(&[0xc7, 2, 5, 0, 0, 0, 0x8b, 0x45, 8]);
        // cmp dword ptr [variable], 0; je out; call idle; push 1; lea edx, [esp]; call middle
        code.put(&[0x83, 0x3d]).put(&VARIABLE).put(&[0]);
        code.short(0x74, "out").call("idle");
        code.put(&[0x6a, 1, 0x8d, 0x14, 0x24]).call("middle");
        // jmp to itself; mov esp, ebp; pop ebp; ret
        code.put(&[0xeb, 0xfe]).place("out");
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    };
    // mov eax, esp; push 9; call middle; pop ecx; mov [eax+4], ecx
    let record = |code: &mut Code| {
        let body = |code: &mut Code| {
            code.put(&[0x8b, 0xc4, 0x6a, 9]).call("middle");
            code.put(&[0x59, 0x89, 0x48, 4]);
        };
        guard(code, |_| {}, body);
    };
    let cases: [(&str, Code, &str, Gpr); 4] = [
        (
            "a handler that it replaces",
            image(&replaces, &plain),
            "back",
            ECX,
        ),
        ("an address below ESP", image(&below, &plain), "back", ESI),
        (
            "an argument that it changes",
            image(&changes, &record),
            "handled",
            EBP,
        ),
        (
            "nothing",
            image(
                &|code| {
                    code.call("idle").put(&[0xc3]);
                },
                &plain,
            ),
            "back",
            ESI,
        ),
    ];
    let mut others = Vec::new();
    for (name, mut code, place, reg) in cases {
        let (own, caller) = (("middle", "middle", EBP), ("start", place, reg));
        let [alone] = ask_each(&mut code.clone(), [&[caller]]);
        let [together] = ask_each(&mut code.clone(), [&[own, caller]]);
        let [again, _] = ask_each(&mut code.clone(), [&[caller], &[own]]);
        let [_, after] = ask_each(&mut code, [&[own], &[caller]]);
        for (order, answer) in [("together", together), ("before", again), ("after", after)] {
            if answer != alone {
                others.push(format!("{name}, {order}: {answer:?}, alone {alone:?}"));
            }
        }
    }
    assert!(others.is_empty(), "{others:#?}");
}
