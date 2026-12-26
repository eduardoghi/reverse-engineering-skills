#![forbid(unsafe_code)]
//! Borland names and Delphi signatures. Fixtures use only names of the standard RTL and VCL or
//! synthetic ones.

use bpl_xref::abi::{
    CallConv, Grammar, Loc, MAX_DEPTH, MAX_PARAMS, Marker, Mods, SelfKind, SelfRegister,
    SigCompleteness, Signature, StackKnowledge, Stop, TRUNCATION_FLOOR, Ty, settle_self, signature,
};
use bpl_xref::{Budget, Limits};
use iced_x86::Register;

const EAX: Loc = Loc::Reg(Register::EAX);
const EDX: Loc = Loc::Reg(Register::EDX);
const ECX: Loc = Loc::Reg(Register::ECX);

fn sig(name: &[u8]) -> Signature {
    signature(name, &mut Budget::default()).expect("default budget")
}

fn locs(sig: &Signature) -> Vec<Loc> {
    sig.params().iter().map(|param| param.loc()).collect()
}

fn work(name: &[u8]) -> u64 {
    let mut budget = Budget::default();
    let _ = signature(name, &mut budget);
    budget.used().work
}

fn stack(dword: u16, dwords: u8) -> Loc {
    Loc::Stack { dword, dwords }
}

// Register convention, with the stack counts measured as `ret N` in Delphi 5 packages.
#[test]
fn rtl_routines_place_parameters_in_eax_edx_ecx_then_the_stack() {
    let s = sig(b"@Sysutils@IntToStr$qqri");
    assert_eq!(s.completeness(), SigCompleteness::Complete);
    assert_eq!(s.conv(), Some(CallConv::Register));
    assert_eq!(s.self_kind(), SelfKind::None);
    assert_eq!(s.self_register(), SelfRegister::No);
    assert_eq!(locs(&s), [EAX]);
    // the string result goes in EDX, so nothing more is on the stack
    assert_eq!(s.stack(), StackKnowledge::Exact(0));

    let s = sig(b"@Sysutils@FloatToStr$qqrxg");
    assert_eq!(locs(&s), [stack(0, 3)]);
    assert_eq!(s.stack(), StackKnowledge::Exact(3));

    let s = sig(b"@Sysutils@StrToInt64$qqrx17System@AnsiString");
    assert_eq!(locs(&s), [EAX]);

    // three registers taken, so the hidden result may add a dword (`ret 4` measured)
    let s = sig(b"@Sysutils@Format$qqrx17System@AnsiStringpx14System@TVarRecxi");
    assert_eq!(locs(&s), [EAX, EDX, ECX]);
    assert_eq!(s.stack(), StackKnowledge::Range { min: 0, max: 1 });
    assert_eq!(
        s.params()[1].mods(),
        Mods::new(Mods::POINTER | Mods::CONST, 1)
    );
}

#[test]
fn stack_parameters_are_counted_from_the_top_in_declaration_order() {
    let s = sig(b"@Unit@Fn$qqrdijf");
    assert_eq!(locs(&s), [stack(3, 2), EAX, stack(1, 2), stack(0, 1)]);
    assert_eq!(s.stack(), StackKnowledge::Exact(5));
    // with the registers full, the place of the hidden result is not known
    let s = sig(b"@Unit@Fn$qqrdiii");
    assert_eq!(locs(&s), [Loc::Unknown, EAX, EDX, ECX]);
    assert_eq!(s.stack(), StackKnowledge::Range { min: 2, max: 3 });
}

#[test]
fn methods_take_self_in_eax_even_without_a_t_class() {
    let s = sig(b"@Classes@TList@Add$qqrpv");
    assert_eq!(s.self_kind(), SelfKind::Instance);
    assert_eq!(s.self_register(), SelfRegister::Reg(Register::EAX));
    assert_eq!(locs(&s), [EDX]);
    assert_eq!(s.stack(), StackKnowledge::Exact(0));
    let s = sig(b"@Sysutils@Exception@Message$qqrv");
    assert_eq!(s.self_kind(), SelfKind::Instance);
    assert_eq!(s.components(), 3);
}

#[test]
fn constructors_and_destructors_take_a_flag_in_dl() {
    let s = sig(b"@Sysutils@Exception@$bctr$qqrx17System@AnsiString");
    assert_eq!(s.marker(), Marker::Constructor);
    assert!(s.hidden_flag_dl());
    assert!(s.returns_object_in_eax());
    // EAX holds the class or the instance, depending on DL
    assert_eq!(s.self_kind(), SelfKind::Ambiguous);
    assert_eq!(s.self_register(), SelfRegister::Unknown);
    // the one of a record takes no flag, so the register of the parameter is not known
    assert_eq!(locs(&s), [Loc::Unknown]);
    assert_eq!(s.stack(), StackKnowledge::Exact(0));
    assert_eq!(s.class_stack(), None);
    // a constructor has no hidden result, so a full set of registers keeps the stack exact
    let s = sig(b"@Classes@TFoo@$bctr$qqrii");
    assert_eq!(locs(&s), [Loc::Unknown; 2]);
    assert_eq!(s.stack(), StackKnowledge::Range { min: 0, max: 1 });
    assert_eq!(s.class_stack(), Some(StackKnowledge::Exact(1)));
    // a parameter that always goes on the stack is at one place in both readings
    let s = sig(b"@Classes@TFoo@$bctr$qqrid");
    assert_eq!(locs(&s), [Loc::Unknown, stack(0, 2)]);
    assert_eq!(s.stack(), StackKnowledge::Exact(2));
    assert_eq!(s.class_stack(), None);

    let s = sig(b"@Classes@TList@$bdtr$qqrv");
    assert_eq!(s.marker(), Marker::Destructor);
    assert!(s.hidden_flag_dl());
    assert!(!s.returns_object_in_eax());
    assert_eq!(s.self_kind(), SelfKind::Instance);
    assert_eq!(s.stack(), StackKnowledge::Exact(0));
}

#[test]
fn no_routine_other_than_a_constructor_states_a_result() {
    for name in [
        &b"@Sysutils@IntToStr$qqri"[..],
        b"@Classes@TList@$bdtr$qqrv",
        b"@Classes@TList@Add$qqrpv",
        b"@System@TInterfacedObject@QueryInterface$qqsrx5_GUIDpv",
        b"@Unit@TFoo@$bctr$qqsi",
    ] {
        assert!(!sig(name).returns_object_in_eax());
    }
}

// The three measured readings of Self, and `Ambiguous` keeping the locations both share.
#[test]
fn a_metaclass_first_parameter_is_ambiguous_but_keeps_shared_locations() {
    // class method (EAX is the metaclass) or instance method that takes a class (EAX is Self)
    let s = sig(b"@System@TObject@InheritsFrom$qqrp17System@TMetaClass");
    assert_eq!(s.self_kind(), SelfKind::Ambiguous);
    assert_eq!(s.self_register(), SelfRegister::Unknown);
    assert_eq!(locs(&s), [Loc::Unknown]);
    assert_eq!(s.stack(), StackKnowledge::Exact(0));

    let s = sig(b"@Unit@TFoo@Bar$qqrp17System@TMetaClassd");
    assert_eq!(locs(&s), [Loc::Unknown, stack(0, 2)]);
    assert_eq!(s.stack(), StackKnowledge::Exact(2));

    // the readings differ in registers and stack, so only the hull of the stack survives
    let s = sig(b"@Unit@TFoo@Bar$qqrp17System@TMetaClassiid");
    assert_eq!(locs(&s), [Loc::Unknown; 4]);
    assert_eq!(s.stack(), StackKnowledge::Range { min: 2, max: 4 });

    // a unit routine with a class parameter has no Self
    let s = sig(b"@Classes@RegisterClass$qqrp17System@TMetaClass");
    assert_eq!(s.self_kind(), SelfKind::None);
    assert_eq!(locs(&s), [EAX]);
}

#[test]
fn compiler_helpers_get_no_layout_from_their_name() {
    for name in [
        &b"@System@@LStrAsg$qqrv"[..],
        b"@System@@TryFinallyExit$qqrv",
    ] {
        let s = sig(name);
        assert!(s.helper());
        assert_eq!(s.completeness(), SigCompleteness::Complete);
        assert_eq!(s.self_kind(), SelfKind::None);
        assert_eq!(s.stack(), StackKnowledge::Unknown);
    }
    let s = sig(b"@System@@LStrCatN$qqrpi");
    assert_eq!(locs(&s), [Loc::Unknown]);
}

#[test]
fn stdcall_and_cdecl_leave_the_places_unknown() {
    let s = sig(b"@System@TInterfacedObject@QueryInterface$qqsrx5_GUIDpv");
    assert_eq!(s.conv(), Some(CallConv::Stdcall));
    assert_eq!(s.self_kind(), SelfKind::Instance);
    assert_eq!(s.self_register(), SelfRegister::Unknown);
    assert_eq!(locs(&s), [Loc::Unknown; 2]);
    // Self and two pointers, and maybe a hidden result
    assert_eq!(s.stack(), StackKnowledge::Range { min: 3, max: 4 });

    let s = sig(b"@Unit@Fn$qpxce");
    assert_eq!(s.conv(), Some(CallConv::Cdecl));
    assert_eq!(s.params()[1].ty(), Ty::Varargs);
    assert_eq!(s.stack(), StackKnowledge::Exact(0));

    let s = sig(b"@Unit@Fn$qrx7TObject");
    assert_eq!(s.conv(), Some(CallConv::Cdecl));
    assert_eq!(s.stack(), StackKnowledge::Exact(0));

    // an unknown convention letter decodes, without a layout
    let s = sig(b"@Unit@Fn$qqmi");
    assert_eq!(s.completeness(), SigCompleteness::Complete);
    assert_eq!(s.conv(), None);
    assert_eq!(s.stack(), StackKnowledge::Unknown);
    // a structor outside the register convention has no known flag
    let s = sig(b"@Unit@TFoo@$bctr$qqsi");
    assert!(!s.hidden_flag_dl());
    assert_eq!(s.stack(), StackKnowledge::Unknown);
}

// The forms the Python reader gets wrong (`y`, `z`, `q...$`, `a<N>$`, `t`).
#[test]
fn measured_forms_decode_and_take_their_measured_size() {
    let s = sig(b"@Unit@Fn$qqryqqrp14System@TObject$v");
    assert_eq!(s.params().len(), 1);
    assert!(s.params()[0].mods().has(Mods::CLOSURE));
    assert_eq!(s.params()[0].ty(), Ty::Proc { params: 1 });
    assert_eq!(locs(&s), [stack(0, 2)]);
    assert_eq!(s.stack(), StackKnowledge::Exact(2));

    let s = sig(b"@Unit@Fn$qqrzcuc");
    assert_eq!(locs(&s), [EAX, EDX]);
    assert!(s.params()[0].mods().has(Mods::SIGNED));

    let s = sig(b"@Unit@Fn$qqrpqqrii$vi");
    assert_eq!(s.params()[0].ty(), Ty::Proc { params: 2 });
    assert_eq!(locs(&s), [EAX, EDX]);

    let s = sig(b"@Unit@Fn$qqra4$ii");
    assert_eq!(s.params()[0].ty(), Ty::Array { len: 4 });
    assert_eq!(locs(&s), [Loc::Unknown, Loc::Unknown]);
    assert_eq!(s.stack(), StackKnowledge::Unknown);
    let s = sig(b"@Unit@Fn$qqrpa2$a3$ii");
    assert_eq!(locs(&s), [EAX, EDX]);

    let name = b"@Unit@Fn$qqrp13Classes@TListt1";
    let s = sig(name);
    assert_eq!(s.completeness(), SigCompleteness::Complete);
    assert_eq!(s.params().len(), 2);
    assert_eq!(s.params()[1].named(name), Some(&b"Classes@TList"[..]));
    assert!(s.params()[1].mods().has(Mods::POINTER));
    assert_eq!(locs(&s), [EAX, EDX]);
}

#[test]
fn named_types_without_a_measured_size_stop_the_layout() {
    // a set may take a register or not, so nothing after it is placed
    let s = sig(b"@Unit@Fn$qqri15Graphics@TColorid");
    assert_eq!(locs(&s), [EAX, Loc::Unknown, Loc::Unknown, Loc::Unknown]);
    assert_eq!(s.stack(), StackKnowledge::Unknown);
    let s = sig(b"@Unit@Fn$qqrdx16System@TDateTime");
    assert_eq!(locs(&s), [Loc::Unknown, Loc::Unknown]);
    // `var` and pointers to them are one register
    let s = sig(b"@Unit@Fn$qqrr16System@TDateTime");
    assert_eq!(locs(&s), [EAX]);
    let s = sig(b"@Unit@Fn$qqrx14System@Variant45System@%DelphiInterface$t17System@IInterface%");
    assert_eq!(locs(&s), [EAX, EDX]);
}

#[test]
fn non_functions_and_undecorated_names() {
    assert_eq!(
        sig(b"@$xp$14Classes@TList").completeness(),
        SigCompleteness::NotFunction
    );
    assert_eq!(sig(b"@$xp$14Classes@TList").grammar(), Grammar::Rtti);
    assert_eq!(
        sig(b"@Classes@TList@").completeness(),
        SigCompleteness::NotFunction
    );
    assert_eq!(
        sig(b"@Forms@Application").completeness(),
        SigCompleteness::NotFunction
    );
    let s = sig(b"GetProcAddress");
    assert_eq!(s.completeness(), SigCompleteness::Malformed);
    assert_eq!(s.grammar(), Grammar::Undecorated);
    assert_eq!(s.conv(), None);
    assert_eq!(s.self_kind(), SelfKind::Ambiguous);
    assert!(s.params().is_empty());
}

#[test]
fn templates_hide_dollars_and_ats_in_components() {
    let s = sig(b"@System@%DynamicArray$t17System@AnsiString%@Clear$qqrv");
    assert_eq!(s.completeness(), SigCompleteness::Complete);
    assert_eq!(s.components(), 3);
    assert_eq!(s.self_kind(), SelfKind::Instance);
    assert!(!s.helper());
    // a template that does not close breaks the grammar
    for name in [&b"@System@%DynamicArray$i@Clear$qqrv"[..], b"@A@B%x$qqri"] {
        let s = sig(name);
        assert_eq!(s.grammar(), Grammar::Invalid);
        assert_eq!(s.completeness(), SigCompleteness::Malformed);
    }
}

/// The arguments of a template can be templates, and can be none at all.
#[test]
fn templates_can_be_inside_others() {
    let names: [(&[u8], u32); 4] = [
        (
            b"@Unit@%TList__1$21Unit@%TPair__2$12Unit@TOther%%@Run$qqrii",
            3,
        ),
        (
            b"@Unit@%TMap__1$44Unit@%TPair__2$26Unit@%TList__1$12Unit@TOne%%%@TKeys@Run$qqrii",
            4,
        ),
        (b"@Unit@%TMap__1$i%@%TKeys$%@Run$qqrii", 4),
        (b"@Unit@TOne@%Get$21Unit@%TPair__2$ii%%$qqrii", 3),
    ];
    for (name, components) in names {
        let s = sig(name);
        assert_eq!(s.completeness(), SigCompleteness::Complete);
        assert_eq!(s.components(), components);
        assert_eq!(s.self_kind(), SelfKind::Instance);
        assert_eq!(locs(&s), [EDX, ECX]);
        assert!(!s.helper());
    }
    // The class itself has no signature.
    let class = sig(b"@Unit@%TList__1$21Unit@%TPair__2$12Unit@TOther%%@");
    assert_eq!(class.grammar(), Grammar::NoMarker);
    assert_eq!(class.completeness(), SigCompleteness::NotFunction);
    for name in [
        &b"@Unit@%TList__1$21Unit@%TPair__2$ii%@Run$qqri"[..],
        b"@Unit@%TList__1$i%%@Run$qqri",
        b"@Unit@%TList__1$21Unit@%TPair__2$ii%",
    ] {
        assert_eq!(sig(name).grammar(), Grammar::Invalid);
    }
}

// Adversarial names of the 4A plan, section 6.1.
#[test]
fn malformed_names_are_never_complete() {
    for name in [
        &b"@Unit@Fn$"[..],
        b"@Unit@Fn$q",
        b"@Unit@Fn$qq",
        b"@Unit@Fn$qqr",
        b"@Unit@Fn$qqr9Sys",
        b"@Unit@Fn$qqr123456System@X",
        b"@Unit@Fn$qqrt0",
        b"@Unit@Fn$qqrit2",
        b"@Unit@Fn$qqritz",
        b"@Unit@Fn$qqrt",
        b"@Unit@Fn$qqra$i",
        b"@Unit@Fn$qqra99$",
        b"@Unit@Fn$qqra99",
        b"@Unit@Fn$qqrpqqri",
        b"@Unit@Fn$qqry",
        b"@Unit@Fn$qqrK",
        b"@Unit@Fn$bctr",
        b"@Unit@Fn$x",
        b"@Unit@Fn$xp",
        b"@Unit@Fn$zqqrv",
    ] {
        let s = sig(name);
        assert_eq!(
            s.completeness(),
            SigCompleteness::Malformed,
            "{}",
            String::from_utf8_lossy(name)
        );
        assert!(s.params().is_empty());
        assert_eq!(s.conv(), None);
        assert_eq!(s.stack(), StackKnowledge::Unknown);
    }
}

fn long_name(class_len: usize, params: &[u8]) -> Vec<u8> {
    let mut name = b"@Unit@T".to_vec();
    name.extend(std::iter::repeat_n(b'A', class_len));
    name.extend_from_slice(b"@Method$qqr");
    name.extend_from_slice(params);
    name
}

#[test]
fn names_cut_at_the_linker_length_are_truncated_and_short_ones_malformed() {
    let params = b"ix17System@AnsiStringp13Classes@TListd";
    let full = long_name(260, params);
    assert_eq!(sig(&full).completeness(), SigCompleteness::Truncated);
    for cut in [TRUNCATION_FLOOR, TRUNCATION_FLOOR + 1] {
        let mut name = long_name(cut - 18 - 11, params);
        name.truncate(cut);
        let s = sig(&name);
        assert_eq!(s.completeness(), SigCompleteness::Truncated, "{cut}");
        assert_eq!(s.grammar(), Grammar::EndOfName);
        assert_eq!(s.stack(), StackKnowledge::Unknown);
        assert!(s.params().iter().all(|p| p.loc() == Loc::Unknown));
    }
    // the same construction ending inside a length at 100 bytes
    let mut name = long_name(60, params);
    name.truncate(100);
    assert_eq!(sig(&name).grammar(), Grammar::EndOfName);
    assert_eq!(sig(&name).completeness(), SigCompleteness::Malformed);
    // a long name that reads to the end may still have lost parameters
    let s = sig(&long_name(TRUNCATION_FLOOR, b"i"));
    assert_eq!(s.grammar(), Grammar::Full);
    assert_eq!(s.completeness(), SigCompleteness::Truncated);
    // so does one that lost its marker or ends in an invalid byte
    assert_eq!(
        sig(&long_name(TRUNCATION_FLOOR, b"")[..TRUNCATION_FLOOR]).completeness(),
        SigCompleteness::Truncated
    );
    let s = sig(&long_name(TRUNCATION_FLOOR, b"iK"));
    assert_eq!(s.grammar(), Grammar::Invalid);
    assert_eq!(s.completeness(), SigCompleteness::Truncated);
    assert!(s.params().is_empty());
}

#[test]
fn overloads_differ_only_in_their_types() {
    let signed = sig(b"@Unit@Fn$qqri");
    let unsigned = sig(b"@Unit@Fn$qqrui");
    assert_eq!(locs(&signed), locs(&unsigned));
    assert_ne!(signed.params()[0].mods(), unsigned.params()[0].mods());
    let a = b"@Unit@Fn$qqrp8UnitA@TXt1";
    let b = b"@Unit@Fn$qqrp8UnitB@TXt1";
    assert_eq!(sig(a).params()[1].named(a), Some(&b"UnitA@TX"[..]));
    assert_eq!(sig(b).params()[1].named(b), Some(&b"UnitB@TX"[..]));
}

fn nested(levels: usize) -> Vec<u8> {
    let mut name = b"@Unit@Fn$qqr".to_vec();
    for _ in 0..levels {
        name.extend_from_slice(b"pqqr");
    }
    name.push(b'i');
    for _ in 0..levels {
        name.extend_from_slice(b"$v");
    }
    name
}

#[test]
fn nesting_and_parameter_counts_are_bounded_apart_from_malformed_names() {
    let deepest = nested(MAX_DEPTH as usize);
    assert_eq!(MAX_DEPTH, 7);
    assert_eq!(sig(&deepest).completeness(), SigCompleteness::Complete);
    assert_eq!(locs(&sig(&deepest)), [EAX]);
    assert!(matches!(
        signature(&nested(MAX_DEPTH as usize + 1), &mut Budget::default()),
        Err(Stop::Bound)
    ));
    let mut deep_arrays = b"@Unit@Fn$qqr".to_vec();
    for _ in 0..=MAX_DEPTH {
        deep_arrays.extend_from_slice(b"a2$");
    }
    deep_arrays.push(b'i');
    assert!(matches!(
        signature(&deep_arrays, &mut Budget::default()),
        Err(Stop::Bound)
    ));
    // a method pointer inside a procedural type
    let s = sig(b"@Unit@Fn$qqrpqqryqqrv$v$v");
    assert_eq!(s.completeness(), SigCompleteness::Complete);

    let mut most = b"@Unit@Fn$qqri".to_vec();
    most.extend(std::iter::repeat_n(*b"t1", MAX_PARAMS - 1).flatten());
    let s = sig(&most);
    assert_eq!(s.params().len(), MAX_PARAMS);
    assert_eq!(s.stack(), StackKnowledge::Range { min: 61, max: 62 });
    most.extend_from_slice(b"t1");
    assert!(matches!(
        signature(&most, &mut Budget::default()),
        Err(Stop::Bound)
    ));
}

#[test]
fn enormous_names_cost_what_they_read() {
    let mut name = long_name(4096 - 18, b"");
    name.truncate(4096);
    assert_eq!(name.len(), 4096);
    assert_eq!(sig(&name).completeness(), SigCompleteness::Truncated);
    assert!(work(&name) <= 4 * 4096 + 64);
    let ats = vec![b'@'; 100_000];
    assert_eq!(sig(&ats).completeness(), SigCompleteness::Truncated);
    assert!(work(&ats) <= 4 * 100_000 + 64);
    let mut repeats = b"@Unit@Fn$qqri".to_vec();
    repeats.extend(std::iter::repeat_n(*b"t1", 2000).flatten());
    assert!(work(&repeats) <= 4 * repeats.len() as u64 + 64);
}

// A method pointer written `ynp` before its procedural type is passed by value, two dwords that
// the callee removes, as the `ret 8` of such routines in Delphi 5 packages shows. Only `r` makes
// it one pointer in a register.
#[test]
fn a_method_pointer_with_a_pointer_modifier_takes_two_stack_dwords() {
    let s = sig(b"@Unit@Fn$qqrynpqqrp14System@TObject$v");
    assert_eq!(s.params()[0].ty(), Ty::Proc { params: 1 });
    assert_eq!(locs(&s), [stack(0, 2)]);
    assert_eq!(s.stack(), StackKnowledge::Exact(2));
    let s = sig(b"@Unit@TFoo@SetOnEvent$qqrynpqqrp14System@TObject$v");
    assert_eq!(locs(&s), [stack(0, 2)]);
    assert_eq!(s.stack(), StackKnowledge::Exact(2));
    let s = sig(b"@Unit@Fn$qqrrynpqqrp14System@TObject$v");
    assert_eq!(locs(&s), [EAX]);
    assert_eq!(s.stack(), StackKnowledge::Exact(0));
}

// The three readings of Self, settled by the dwords the body removes.
#[test]
fn the_count_a_body_removes_settles_the_reading_of_self() {
    let name = b"@Unit@TFoo@Bar$qqrp17System@TMetaClassiid";
    let mut budget = Budget::default();
    let parsed = signature(name, &mut budget).unwrap();
    assert_eq!(parsed.self_kind(), SelfKind::Ambiguous);
    // Self in EAX leaves 3 or 4 dwords on the stack, the metaclass in EAX 2 or 3
    assert_eq!(parsed.stack(), StackKnowledge::Range { min: 2, max: 4 });
    for (pops, kind) in [
        (16, SelfKind::Instance),
        (8, SelfKind::MetaclassFirstParam),
        (12, SelfKind::Ambiguous),
        (0, SelfKind::Ambiguous),
        (10, SelfKind::Ambiguous),
    ] {
        assert_eq!(settle_self(&parsed, name, pops, &mut budget).unwrap(), kind);
    }
    // a name that is not ambiguous keeps its kind
    let plain = b"@Unit@TFoo@Bar$qqri";
    let parsed = signature(plain, &mut budget).unwrap();
    assert_eq!(
        settle_self(&parsed, plain, 0, &mut budget).unwrap(),
        parsed.self_kind()
    );
}

// Only `ynp` is measured. A const method pointer keeps the two dwords, and a pointer before `y`
// or a second pointer after it is not read.
#[test]
fn only_the_measured_pointer_forms_of_a_method_pointer_are_read() {
    let s = sig(b"@Unit@Fn$qqrxynpqqrp14System@TObject$v");
    assert_eq!(s.completeness(), SigCompleteness::Complete);
    assert_eq!(s.stack(), StackKnowledge::Exact(2));
    for name in [
        &b"@Unit@Fn$qqrpynpqqrp14System@TObject$v"[..],
        b"@Unit@Fn$qqrppynpqqrp14System@TObject$v",
        b"@Unit@Fn$qqrynppqqrp14System@TObject$v",
    ] {
        let s = sig(name);
        assert_eq!(s.completeness(), SigCompleteness::Malformed, "{name:?}");
        assert_eq!(s.stack(), StackKnowledge::Unknown);
    }
}

#[test]
fn mixed_conventions() {
    let s = sig(b"@Unit@TFoo@Bar$qqsi");
    assert_eq!(s.self_kind(), SelfKind::Instance);
    assert_eq!(s.stack(), StackKnowledge::Range { min: 2, max: 3 });
    let s = sig(b"@Unit@Fn$qqriiid");
    assert_eq!(s.stack(), StackKnowledge::Range { min: 2, max: 3 });
    let s = sig(b"@Unit@TFoo@$bctr$qqryqqrv$v");
    assert_eq!(locs(&s), [stack(0, 2)]);
    assert_eq!(s.stack(), StackKnowledge::Exact(2));
    let s = sig(b"@Unit@TFoo@Bar$xqqri");
    assert!(s.const_method());
    assert_eq!(locs(&s), [EDX]);
}

#[test]
fn dotted_units_decode_with_more_components() {
    // Delphi 2009 and later write `System.Classes` as two components. Nothing was measured on
    // these names, so only the grammar is checked here.
    let s = sig(b"@System@Classes@TList@Add$qqrpv");
    assert_eq!(s.completeness(), SigCompleteness::Complete);
    assert_eq!(s.components(), 4);
    assert_eq!(s.params().len(), 1);
}

// Properties.

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn random_name(rng: &mut Rng) -> Vec<u8> {
    let alphabet = b"@$%qrsxpuwzynatvcsilfdgjbo0123456789_ABCTe";
    let mut name = [&b"@U@F$qqr"[..], b"@U@T@F$qqs", b"@U@T@$bctr$q", b"@"][rng.below(4)].to_vec();
    for _ in 0..rng.below(300) {
        name.push(alphabet[rng.below(alphabet.len())]);
    }
    name
}

/// A random name the grammar reads in full.
fn valid_name(rng: &mut Rng, class_len: usize) -> Vec<u8> {
    let member = class_len >= TRUNCATION_FLOOR || rng.below(5) > 0;
    let mut name = if member {
        b"@Unit@T".to_vec()
    } else {
        b"@Unit@Fn".to_vec()
    };
    if name.ends_with(b"T") {
        name.extend(std::iter::repeat_n(b'C', class_len));
        name.extend_from_slice([&b"@M$"[..], b"@$bctr$", b"@$bdtr$", b"@M$x"][rng.below(4)]);
    } else {
        name.push(b'$');
    }
    name.extend_from_slice([&b"qqr"[..], b"qqs", b"q"][rng.below(3)]);
    let tokens: [&[u8]; 16] = [
        b"i",
        b"uc",
        b"zc",
        b"d",
        b"g",
        b"j",
        b"f",
        b"o",
        b"x17System@AnsiString",
        b"p13Classes@TList",
        b"r15Graphics@TColor",
        b"yqqrp14System@TObject$v",
        b"pqqrii$v",
        b"a3$i",
        b"p17System@TMetaClass",
        b"t1",
    ];
    let count = rng.below(9);
    if count == 0 {
        name.push(b'v');
    }
    for index in 0..count {
        let token = tokens[rng.below(tokens.len() - usize::from(index == 0))];
        name.extend_from_slice(token);
    }
    name
}

#[test]
fn property_random_names_never_panic_and_work_is_linear() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for _ in 0..200_000 {
        let name = random_name(&mut rng);
        let cost = work(&name);
        assert!(
            cost <= 4 * name.len() as u64 + 64,
            "work {cost} for {name:?}"
        );
    }
}

#[test]
fn property_same_name_same_signature_in_any_order() {
    let mut rng = Rng(7);
    let names: Vec<Vec<u8>> = (0..2_000)
        .map(|i| {
            if i % 2 == 0 {
                random_name(&mut rng)
            } else {
                valid_name(&mut rng, 4)
            }
        })
        .collect();
    let first: Vec<_> = names
        .iter()
        .map(|n| format!("{:?}", signature(n, &mut Budget::default())))
        .collect();
    let mut order: Vec<usize> = (0..names.len()).collect();
    for i in (1..order.len()).rev() {
        order.swap(i, rng.below(i + 1));
    }
    let mut shared = Budget::default();
    for &i in &order {
        let again = format!("{:?}", signature(&names[i], &mut shared));
        assert_eq!(again, first[i]);
    }
}

fn weaker_or_equal(cut: &Signature, full: &Signature) {
    assert_ne!(cut.completeness(), SigCompleteness::Complete);
    assert!(
        full.stack().le(cut.stack()),
        "{:?} {:?} {:?} {:?}",
        full.stack(),
        cut.stack(),
        full.marker(),
        cut.marker()
    );
    for (index, param) in cut.params().iter().enumerate() {
        assert!(
            param.loc() == Loc::Unknown
                || full.params().get(index).map(|p| p.loc()) == Some(param.loc())
        );
    }
    assert!(!cut.hidden_flag_dl() || full.hidden_flag_dl());
    assert!(!cut.returns_object_in_eax() || full.returns_object_in_eax());
    assert_eq!(cut.class_stack(), None);
    if cut.self_register() != SelfRegister::Unknown {
        assert_eq!(cut.self_register(), full.self_register());
    }
}

#[test]
fn property_cutting_a_name_never_gives_a_stronger_signature() {
    let mut rng = Rng(42);
    for _ in 0..400 {
        // a complete name long enough to be cut by the linker, compared with each cut
        let short = valid_name(&mut rng, 4);
        assert_eq!(
            sig(&short).completeness(),
            SigCompleteness::Complete,
            "{short:?}"
        );
        let mut long = valid_name(&mut rng, TRUNCATION_FLOOR);
        if sig(&long).params().is_empty() {
            // `v` only stands alone, so it gives way to the parameter
            long.pop();
        }
        long.extend_from_slice(b"i");
        let full = sig(&long);
        assert_eq!(full.grammar(), Grammar::Full);
        for cut in TRUNCATION_FLOOR..long.len() {
            weaker_or_equal(&sig(&long[..cut]), &full);
        }
        // a short name cut inside a token is malformed, and one cut before its marker is data
        for cut in 1..short.len() {
            let s = sig(&short[..cut]);
            match s.grammar() {
                Grammar::Full => assert_eq!(s.completeness(), SigCompleteness::Complete),
                Grammar::NoMarker => assert_eq!(s.completeness(), SigCompleteness::NotFunction),
                _ => assert_eq!(s.completeness(), SigCompleteness::Malformed),
            }
        }
    }
}

#[test]
fn property_stack_knowledge_is_a_lattice() {
    let mut values = vec![StackKnowledge::Unknown];
    for min in 0..5u16 {
        values.push(StackKnowledge::Exact(min));
        for max in min + 1..5 {
            values.push(StackKnowledge::Range { min, max });
        }
    }
    for &a in &values {
        assert!(a.le(a));
        assert_eq!(a.join(a), a);
        assert!(a.le(StackKnowledge::Unknown));
        for &b in &values {
            let j = a.join(b);
            assert_eq!(j, b.join(a));
            assert!(a.le(j) && b.le(j));
            for &c in &values {
                assert_eq!(a.join(b).join(c), a.join(b.join(c)));
                // the join is the least upper bound
                if a.le(c) && b.le(c) {
                    assert!(j.le(c));
                }
            }
        }
    }
    assert!(StackKnowledge::Exact(2).le(StackKnowledge::Range { min: 2, max: 3 }));
    assert!(!StackKnowledge::Range { min: 2, max: 3 }.le(StackKnowledge::Exact(2)));
}

fn limited(work: u64, memory: u64) -> Budget {
    Budget::new(Limits {
        work,
        memory_bytes: memory,
        ..Limits::default()
    })
}

#[test]
fn property_an_exhausted_budget_is_a_resource_error_never_a_signature() {
    let mut rng = Rng(3);
    let mut names: Vec<Vec<u8>> = vec![
        b"@Sysutils@Format$qqrx17System@AnsiStringpx14System@TVarRecxi".to_vec(),
        b"@Unit@TFoo@Bar$qqrp17System@TMetaClassiid".to_vec(),
        nested(MAX_DEPTH as usize),
    ];
    names.extend((0..150).map(|_| valid_name(&mut rng, 4)));
    names.extend((0..150).map(|_| random_name(&mut rng)));
    for name in &names {
        let mut budget = Budget::default();
        let expected = format!("{:?}", signature(name, &mut budget));
        let (needed, memory) = (budget.used().work, budget.used().memory_bytes);
        for limit in 0..needed {
            let result = signature(name, &mut limited(limit, u64::MAX));
            assert!(matches!(result, Err(Stop::Budget(_))), "{limit} {name:?}");
        }
        assert_eq!(
            format!("{:?}", signature(name, &mut limited(needed, u64::MAX))),
            expected
        );
        for limit in [0, memory / 2, memory.saturating_sub(1)] {
            if limit < memory {
                let result = signature(name, &mut limited(u64::MAX, limit));
                assert!(matches!(result, Err(Stop::Budget(_))));
            }
        }
    }
}

// Corrections of the independent review.

#[test]
fn an_array_keeps_only_its_own_modifiers() {
    for name in [&b"@U@F$qqra4$pi"[..], b"@U@F$qqra4$ri"] {
        let s = sig(name);
        assert_eq!(s.completeness(), SigCompleteness::Complete);
        assert!(!s.params()[0].mods().has(Mods::POINTER));
        assert!(!s.params()[0].mods().has(Mods::REFERENCE));
        assert_eq!(locs(&s), [Loc::Unknown]);
        assert_eq!(s.stack(), StackKnowledge::Unknown);
    }
    // nothing after it is placed either
    assert_eq!(locs(&sig(b"@U@F$qqra4$pii")), [Loc::Unknown, Loc::Unknown]);
    // a pointer to an array is one register
    assert_eq!(locs(&sig(b"@U@F$qqrpa4$ii")), [EAX, EDX]);
}

#[test]
fn a_truncated_name_has_no_location_whatever_follows() {
    for tail in [&b"i3Foo"[..], b"ii", b"id", b"i"] {
        let s = sig(&long_name(TRUNCATION_FLOOR, tail));
        assert_eq!(s.completeness(), SigCompleteness::Truncated);
        assert!(
            s.params().iter().all(|p| p.loc() == Loc::Unknown),
            "{tail:?}"
        );
        assert_eq!(s.stack(), StackKnowledge::Unknown);
    }
    for conv in [&b"q"[..], b"qqs"] {
        let mut name = long_name(TRUNCATION_FLOOR, b"");
        name.truncate(name.len() - 3);
        name.extend_from_slice(conv);
        name.extend_from_slice(b"ii");
        let s = sig(&name);
        assert_eq!(s.completeness(), SigCompleteness::Truncated);
        assert_eq!(s.stack(), StackKnowledge::Unknown);
    }
}

#[test]
fn property_a_signature_that_is_not_complete_places_nothing() {
    let mut rng = Rng(11);
    for round in 0..400 {
        let class = if round % 2 == 0 { 4 } else { TRUNCATION_FLOOR };
        let name = valid_name(&mut rng, class);
        for cut in 1..=name.len() {
            let s = sig(&name[..cut]);
            if s.completeness() == SigCompleteness::Complete {
                continue;
            }
            assert!(
                s.params().iter().all(|p| p.loc() == Loc::Unknown),
                "{name:?} {cut}"
            );
            assert!(
                !matches!(s.stack(), StackKnowledge::Exact(_)),
                "{name:?} {cut}"
            );
            assert!(!s.returns_object_in_eax() || s.completeness() == SigCompleteness::Truncated);
        }
    }
}

#[test]
fn the_three_measured_readings_of_self() {
    // a class without T is still a class
    let s = sig(b"@Sysutils@Exception@Message$qqrv");
    assert_eq!(s.self_kind(), SelfKind::Instance);
    assert_eq!(s.self_register(), SelfRegister::Reg(Register::EAX));
    // a class method and an instance method that takes a TClass decorate alike
    for name in [
        &b"@System@TObject@ClassName$qqrp17System@TMetaClass"[..],
        b"@Classes@TFiler@DefineClass$qqrp17System@TMetaClassi",
    ] {
        let s = sig(name);
        assert_eq!(s.self_kind(), SelfKind::Ambiguous);
        assert_eq!(s.self_register(), SelfRegister::Unknown);
    }
    // the name never settles the metaclass reading
    let mut rng = Rng(5);
    for _ in 0..20_000 {
        let name = if rng.below(2) == 0 {
            valid_name(&mut rng, 4)
        } else {
            random_name(&mut rng)
        };
        if let Ok(s) = signature(&name, &mut Budget::default()) {
            assert_ne!(s.self_kind(), SelfKind::MetaclassFirstParam);
        }
    }
}

#[test]
fn void_closure_and_lengths_follow_the_grammar() {
    for name in [
        &b"@U@F$qqrvi"[..],
        b"@U@F$qqriv",
        b"@U@TFoo@$bctr$qqrxv",
        b"@U@F$qqryi",
        b"@U@F$qqryp7TObject",
        b"@U@F$qqr0",
        b"@U@F$qqr05ABCDE",
        b"@U@F$qK",
    ] {
        let s = sig(name);
        assert_eq!(s.completeness(), SigCompleteness::Malformed, "{name:?}");
        assert_eq!(s.conv(), None);
    }
    for name in [
        &b"@U@F$qqrpv"[..],
        b"@U@F$qqrrv",
        b"@U@F$qqrpqqrv$v",
        b"@U@F$qqrpqqri$pv",
    ] {
        assert_eq!(
            sig(name).completeness(),
            SigCompleteness::Complete,
            "{name:?}"
        );
    }
    // a long name whose list breaks right after `q` keeps no convention
    let mut long = long_name(TRUNCATION_FLOOR, b"");
    long.truncate(long.len() - 3);
    long.extend_from_slice(b"K");
    let s = sig(&long);
    assert_eq!(s.completeness(), SigCompleteness::Truncated);
    assert_eq!(s.conv(), None);
    assert_eq!(s.stack(), StackKnowledge::Unknown);
}
