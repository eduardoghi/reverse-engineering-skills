//! The protocol of `serve`, over text in memory.

mod support;

use std::io::{self, BufReader, Read};

use pe_emu::serve::serve;
use pe_emu::{Emu, Error};
use serde_json::{Value, json};
use support::*;

/// Sends lines and returns how the session ended, and the replies after the first one, which says hello.
fn session(emu: &mut Emu, input: &[u8]) -> (pe_emu::Result<()>, Vec<Value>) {
    let mut output = Vec::new();
    let ended = serve(emu, &mut &input[..], &mut output);
    let text = String::from_utf8(output).expect("UTF-8");
    let mut lines: Vec<Value> = text
        .lines()
        .map(|l| serde_json::from_str(l).expect("JSON"))
        .collect();
    assert_eq!(lines.remove(0)["protocol"], 1);
    (ended, lines)
}

fn raw(emu: &mut Emu, input: &[u8]) -> Vec<Value> {
    let (ended, replies) = session(emu, input);
    ended.expect("the session ends well");
    replies
}

fn lines(requests: &[Value]) -> Vec<u8> {
    let lines: String = requests.iter().map(|r| format!("{r}\n")).collect();
    lines.into_bytes()
}

fn talk(emu: &mut Emu, requests: &[Value]) -> Vec<Value> {
    raw(emu, &lines(requests))
}

/// The replies to requests that end while a handler is waiting.
#[track_caller]
fn cut(emu: &mut Emu, requests: &[Value]) -> Vec<Value> {
    let (ended, replies) = session(emu, &lines(requests));
    assert!(matches!(ended, Err(Error::Refused(text)) if text.contains("has no reply")));
    replies
}

/// One request and its reply.
fn ask(emu: &mut Emu, request: Value) -> Value {
    let mut replies = talk(emu, &[request]);
    assert_eq!(replies.len(), 1, "{replies:?}");
    replies.remove(0)
}

#[track_caller]
fn error(emu: &mut Emu, request: Value, part: &str) {
    let reply = ask(emu, request);
    has(
        reply["error"]
            .as_str()
            .unwrap_or_else(|| panic!("not an error, {reply}")),
        part,
    );
}

const SUB: &str = "8b442404 2b442408 c3";

#[test]
fn the_first_line_describes_the_program() {
    for x64 in [false, true] {
        let mut pe = pe(&["c3"]);
        pe.x64 = x64;
        let mut emu = pe.emu();
        let mut output = Vec::new();
        serve(&mut emu, &mut io::empty(), &mut output).unwrap();
        let hello = json!({
            "protocol": 1, "x64": x64, "base": pe.base(), "size": 0x4000, "teb": emu.teb(), "heap": emu.heap(),
        });
        assert_eq!(serde_json::from_slice::<Value>(&output).unwrap(), hello);
        assert!(output.ends_with(b"}\n"));
    }
}

#[test]
fn a_call_takes_every_kind_of_argument() {
    let pe = pe(&[
        SUB,
        "8b01 03442404 c20400",
        "d9442404 dc442408 c3",
        "8b442404 8b542408 c3",
    ]);
    let mut emu = pe.emu();
    let call = |index, args: Value| json!({ "op": "call", "addr": pe.at(index), "args": args });
    let reply = ask(&mut emu, call(0, json!([["int", 9], ["int", 4]])));
    assert_eq!(reply, json!({ "value": 5, "instructions": 3 }));
    // Two's complement in, unsigned out
    let reply = ask(&mut emu, call(0, json!([["int", -1], ["int", 1]])));
    assert_eq!(reply["value"], 0xFFFF_FFFEu32);

    let object = ask(&mut emu, json!({ "op": "alloc", "size": 8 }))["addr"].clone();
    ask(
        &mut emu,
        json!({ "op": "write", "addr": object, "data": "1e000000" }),
    );
    let mut method = call(1, json!([["int", 12]]));
    method["this"] = object;
    assert_eq!(ask(&mut emu, method.clone())["value"], 42);
    method["conv"] = "cdecl".into();
    assert!(ask(&mut emu, method)["fault"].is_string());

    let mut sum = call(
        2,
        json!([["f32", 0.5f32.to_bits()], ["f64", 0.25f64.to_bits()]]),
    );
    for ret in ["f32", "f64"] {
        sum["ret"] = ret.into();
        assert_eq!(ask(&mut emu, sum.clone())["value"], 0.75f64.to_bits());
    }
    // A result has a sign when its type does
    let mut wide = call(3, json!([["i64", -2]]));
    let mut many =
        json!({ "op": "calls", "addr": pe.at(3), "cases": [[["i64", -2]], [["i64", 5]]] });
    for (ret, value) in [
        ("i64", json!(-2)),
        ("u64", json!(u64::MAX - 1)),
        ("int", json!(u32::MAX - 1)),
        ("i32", json!(-2)),
        ("u16", json!(0xFFFE)),
        ("bool", json!(0xFE)),
    ] {
        wide["ret"] = ret.into();
        many["ret"] = ret.into();
        assert_eq!(ask(&mut emu, wide.clone())["value"], value, "{ret}");
        assert_eq!(ask(&mut emu, many.clone())["values"], json!([value, 5]));
    }
}

#[test]
fn a_call_can_ask_for_its_trace_and_reads() {
    let pe = pe(&["ff742404 e837000000 59 c3", "8b442404 8b4004 c3"]);
    let mut emu = pe.emu();
    let object = emu.alloc(8, None, 16).unwrap();
    let mut call = json!({ "op": "call", "addr": pe.at(0), "args": [["int", object]], "trace": true, "reads": true });
    let reply = ask(&mut emu, call.clone());
    assert_eq!(reply["trace"], json!([pe.at(1)]));
    assert_eq!(reply["reads"], json!([[object + 4, 4]]));
    assert_eq!(
        (&reply["trace_cut"], &reply["reads_cut"]),
        (&json!(false), &json!(false))
    );
    call["trace"] = false.into();
    call["reads"] = Value::Null;
    assert_eq!(
        ask(&mut emu, call),
        json!({ "value": 0, "instructions": 7 })
    );
}

#[test]
fn a_call_has_its_own_limits() {
    let pe = pe(&["ebfe"]);
    let mut emu = pe.emu();
    let limited = json!({ "op": "call", "addr": pe.at(0), "instructions": 1000 });
    has(
        ask(&mut emu, limited)["fault"].as_str().unwrap(),
        "no return after 1000 instructions",
    );
    let limited =
        json!({ "op": "call", "addr": pe.at(0), "instructions": u64::MAX, "seconds": 0.05 });
    has(
        ask(&mut emu, limited)["fault"].as_str().unwrap(),
        "no return after 0.05 s and ",
    );
}

#[test]
fn many_calls_go_in_one_request() {
    // The second function adds its argument to a global and returns it
    let pe = pe(&[
        "8b442404 31d2 f7742408 c3",
        "8b442404 010500204000 a100204000 c3",
    ]);
    let mut emu = pe.emu();
    let cases = json!([[["int", 8], ["int", 2]], [["int", 9], ["int", 3]]]);
    let reply = ask(
        &mut emu,
        json!({ "op": "calls", "addr": pe.at(0), "cases": cases }),
    );
    assert_eq!(reply, json!({ "values": [4, 3] }));
    let cases = json!([
        [["int", 8], ["int", 2]],
        [["int", 1], ["int", 0]],
        [["int", 1], ["int", 1]]
    ]);
    let reply = ask(
        &mut emu,
        json!({ "op": "calls", "addr": pe.at(0), "cases": cases }),
    );
    assert_eq!((&reply["values"], &reply["case"]), (&json!([4]), &json!(1)));
    has(reply["fault"].as_str().unwrap(), "division error");
    let cases = json!([[["int", 8], ["int", 2]], [["int", 1_u64 << 32], ["int", 1]]]);
    let reply = ask(
        &mut emu,
        json!({ "op": "calls", "addr": pe.at(0), "cases": cases }),
    );
    assert_eq!((&reply["values"], &reply["case"]), (&json!([4]), &json!(1)));
    has(reply["error"].as_str().unwrap(), "doesn't fit in 32 bits");

    let id = ask(&mut emu, json!({ "op": "snapshot" }))["id"].clone();
    let mut calls = json!({ "op": "calls", "addr": pe.at(1), "cases": [[["int", 1]], [["int", 2]], [["int", 3]]] });
    assert_eq!(ask(&mut emu, calls.clone())["values"], json!([1, 3, 6]));
    calls["restore"] = id;
    assert_eq!(ask(&mut emu, calls.clone())["values"], json!([1, 2, 3]));
    calls["restore"] = 99.into();
    error(&mut emu, calls, "there is no snapshot 99");
    assert_eq!(
        ask(
            &mut emu,
            json!({ "op": "calls", "addr": pe.at(1), "cases": [] })
        ),
        json!({ "values": [] })
    );
}

#[test]
fn memory_state_and_names() {
    let mut pe = pe(&["c3"]).imports("Ext.dll", &["Zed", "Alpha"]);
    pe.exports = vec![
        (TEXT as u32, "zeta".into()),
        (TEXT as u32 + 1, "alpha \"x\"".into()),
    ];
    let mut emu = pe.emu();
    let block = ask(
        &mut emu,
        json!({ "op": "alloc", "size": 16, "name": "block", "align": 4096 }),
    )["addr"]
        .clone();
    let block = block.as_u64().unwrap();
    assert_eq!(block % 4096, 0);
    let id = ask(&mut emu, json!({ "op": "snapshot" }))["id"].clone();
    assert_eq!(
        ask(
            &mut emu,
            json!({ "op": "write", "addr": block + 4, "data": "00aBCd" })
        ),
        json!({})
    );
    assert_eq!(
        ask(
            &mut emu,
            json!({ "op": "read", "addr": block + 4, "size": 4 })
        ),
        json!({ "data": "00abcd00" })
    );
    let changes = json!({ "op": "changes", "id": id });
    let seen = json!({ "changes": [[block + 4, "00000000", "00abcd00"]], "more": false });
    assert_eq!(ask(&mut emu, changes.clone()), seen);
    assert_eq!(
        ask(&mut emu, json!({ "op": "changes", "id": id, "limit": 0 }))["more"],
        true
    );
    assert_eq!(
        ask(&mut emu, json!({ "op": "where", "addr": block + 4 })),
        json!({ "text": "block+0x4" })
    );
    assert_eq!(
        ask(&mut emu, json!({ "op": "restore", "id": id })),
        json!({})
    );
    assert_eq!(
        ask(&mut emu, changes.clone()),
        json!({ "changes": [], "more": false })
    );
    assert_eq!(
        ask(&mut emu, json!({ "op": "forget", "id": id })),
        json!({})
    );
    error(&mut emu, changes, "there is no snapshot");
    ask(
        &mut emu,
        json!({ "op": "label", "addr": 0x50, "size": 8, "name": "low" }),
    );
    assert_eq!(
        ask(&mut emu, json!({ "op": "where", "addr": 0x54 })),
        json!({ "text": "low+0x4" })
    );

    // The order of the imports is the one of the file, and not of the alphabet
    let mut output = Vec::new();
    serve(
        &mut emu,
        &mut &b"{\"op\":\"names\"}\n{\"op\":\"imports\"}\n"[..],
        &mut output,
    )
    .unwrap();
    let text = String::from_utf8(output).unwrap();
    let lines: Vec<_> = text.lines().skip(1).collect();
    assert_eq!(
        lines[0],
        r#"{"names":[[4198400,"zeta"],[4198401,"alpha \"x\""]]}"#
    );
    assert_eq!(
        lines[1],
        r#"{"imports":{"ext.dll!Zed":4203520,"ext.dll!Alpha":4203524}}"#
    );
}

#[test]
fn an_address_can_be_a_name() {
    // The first function calls the second one
    let mut pe = pe(&["e83b000000 40 c3", "b807000000 c3"]);
    pe.exports = vec![
        (TEXT as u32, "outer".into()),
        (TEXT as u32 + 0x40, "inner".into()),
        (DATA as u32, "total".into()),
    ];
    let requests = |outer: Value, inner: Value, total: Value| {
        [
            json!({ "op": "call", "addr": outer }),
            json!({ "op": "calls", "addr": inner, "cases": [[], []] }),
            json!({ "op": "write", "addr": total, "data": "0102" }),
            json!({ "op": "read", "addr": total, "size": 4 }),
            json!({ "op": "where", "addr": inner }),
            json!({ "op": "label", "addr": total, "size": 8, "name": "sum" }),
            json!({ "op": "where", "addr": total }),
            json!({ "op": "unlock", "addr": inner, "size": 1 }),
            json!({ "op": "stub", "addr": inner, "value": 3 }),
            json!({ "op": "call", "addr": outer }),
            json!({ "op": "stub_calls", "target": inner }),
            json!({ "op": "on", "target": inner, "handler": 1 }),
            json!({ "op": "call", "addr": outer }),
            json!({ "op": "return", "value": 5 }),
            json!({ "op": "on", "target": inner, "builtin": "GetLastError" }),
            json!({ "op": "call", "addr": outer }),
            json!({ "op": "patch", "addr": outer, "data": "c3" }),
            json!({ "op": "read", "addr": outer, "size": 2 }),
            json!({ "op": "read", "addr": "0x401000+1", "size": 1 }),
        ]
    };
    let named = requests("outer".into(), "inner".into(), "total".into());
    let replies = talk(&mut pe.emu(), &named);
    let [outer, inner] = [0, 1].map(|index| pe.at(index).into());
    let numbered = requests(outer, inner, (pe.base() + DATA).into());
    assert_eq!(replies, talk(&mut pe.emu(), &numbered));
    let values: Vec<_> = replies.iter().filter_map(|r| r["value"].as_u64()).collect();
    assert_eq!(values, [8, 4, 6, 1]);
    assert_eq!(replies[1], json!({ "values": [7, 7] }));
    assert_eq!(replies[5], json!({ "addr": pe.base() + DATA }));
    assert_eq!(replies[6], json!({ "text": "sum" }));
    assert_eq!(replies[10], json!({ "count": 1 }));
    assert_eq!(replies[17], json!({ "data": "c33b" }));
    assert_eq!(replies[18], json!({ "data": "3b" }));
}

#[test]
fn functions_are_replaced_by_constants() {
    let pe = pe(&["e83b000000 40 c3", "b801000000 c20400"]);
    let mut emu = pe.emu();
    let call = json!({ "op": "call", "addr": pe.at(0) });
    let stub = json!({ "op": "stub", "addr": pe.at(1), "value": -2, "pops": 0 });
    assert_eq!(ask(&mut emu, stub), json!({}));
    assert_eq!(ask(&mut emu, call.clone())["value"], 0xFFFF_FFFFu32);
    assert_eq!(
        ask(&mut emu, json!({ "op": "stub_calls", "addr": pe.at(1) })),
        json!({ "count": 1 })
    );
    let patch = json!({ "op": "patch", "addr": pe.at(1), "data": "b807000000c3" });
    assert_eq!(ask(&mut emu, patch), json!({}));
    assert_eq!(ask(&mut emu, call)["value"], 8);
    let at = ask(&mut emu, json!({ "op": "callback", "builtin": "_strlen" }))["addr"].clone();
    let text = emu.alloc(8, None, 16).unwrap();
    emu.write(text, b"abc").unwrap();
    assert_eq!(
        ask(
            &mut emu,
            json!({ "op": "call", "addr": at, "args": [["int", text]] })
        )["value"],
        3
    );
}

#[test]
fn a_constant_takes_writes_once_it_is_unlocked() {
    // *a = 7
    let pe = pe(&["8b442404 c70007000000 c3"]);
    let mut emu = pe.emu();
    let at = pe.base() + RELOC + 0x800;
    let store = json!({ "op": "call", "addr": pe.at(0), "args": [["int", at]] });
    has(
        ask(&mut emu, store.clone())["fault"].as_str().unwrap(),
        "which is read-only",
    );
    assert_eq!(
        ask(&mut emu, json!({ "op": "unlock", "addr": at, "size": 4 })),
        json!({})
    );
    assert!(ask(&mut emu, store)["fault"].is_null());
    assert_eq!(dword(&emu, at), 7);
}

#[test]
fn a_built_in_function_removes_what_its_dll_or_the_client_says() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    for (name, pops, left) in [
        ("lstrlenA", Value::Null, 4),
        ("lstrlenA", json!(0), 0),
        ("strlen", Value::Null, 0),
        ("strlen", json!(4), 4),
    ] {
        let at = ask(
            &mut emu,
            json!({ "op": "callback", "builtin": name, "pops": pops }),
        );
        let code = emu.read(at["addr"].as_u64().unwrap(), 9).unwrap();
        let end = if left == 0 {
            vec![0xC3]
        } else {
            vec![0xC2, left, 0]
        };
        assert_eq!(code[6..6 + end.len()], end, "{name} {pops}");
    }
}

#[test]
fn a_handler_asks_and_answers() {
    let pe = pe(&["6a07 e839000000 59 40 c3", "b801000000 c3"]);
    let mut emu = pe.emu();
    let on = json!({ "op": "on", "target": pe.at(1), "handler": 12 });
    let call = json!({ "op": "call", "addr": pe.at(0) });
    assert_eq!(emu.snapshot().unwrap(), 1);
    let requests = [
        on.clone(),
        call.clone(),
        json!({ "op": "where", "addr": 1 }),
        json!({ "op": "calls", "addr": pe.at(0), "cases": [] }),
        json!({ "op": "restore", "id": 1 }),
        json!({ "op": "forget", "id": 1 }),
        json!({ "op": "nothing" }),
        json!({ "op": "return", "value": 41 }),
        json!({ "op": "where", "addr": 2 }),
    ];
    let replies = talk(&mut emu, &requests);
    assert_eq!(replies.len(), 9);
    assert_eq!(replies[1]["handler"], 12);
    let sp = replies[1]["sp"].as_u64().unwrap();
    assert_eq!(
        (dword(&emu, sp), dword(&emu, sp + 4)),
        (pe.at(0) as u32 + 7, 7)
    );
    let junk = 0xBAD0_BAD0u32;
    assert_eq!(
        replies[1]["regs"],
        json!({ "eax": junk, "ecx": junk, "edx": junk })
    );
    assert_eq!(replies[2], json!({ "text": "0x1" }));
    for (reply, op) in replies[3..5].iter().zip(["calls", "restore"]) {
        assert_eq!(
            reply["error"],
            format!("{op} can't be used while a handler is running")
        );
    }
    assert_eq!(replies[5], json!({}));
    assert!(emu.restore(1).is_err());
    assert_eq!(replies[6]["error"], "there is no request called nothing");
    assert_eq!(replies[7], json!({ "value": 42, "instructions": 8 }));

    // Each end of a handler is one line of the client, and the fault goes to the call
    let end = |request: Value| {
        cut(
            &mut pe.emu(),
            &[on.clone(), call.clone(), request, call.clone()],
        )
    };
    for (request, part) in [
        (
            json!({ "op": "fail", "message": "no money" }),
            "no money, running 0x401000",
        ),
        (
            json!({ "op": "fail" }),
            "handler 12 failed, running 0x401000",
        ),
        (
            json!({ "op": "return" }),
            "handler 12 gave no result, value is missing",
        ),
        (
            json!({ "op": "return", "value": 1.5 }),
            "handler 12 gave no result, value is not an integer",
        ),
        (
            json!({ "op": "return", "value": 1, "ret": 1 }),
            "handler 12 gave no result, this request has no field",
        ),
    ] {
        let replies = end(request);
        has(replies[2]["fault"].as_str().unwrap(), part);
        assert_eq!(replies[3]["handler"], 12);
    }
    // Text that is not a request doesn't end it
    let input = format!(
        "{on}\n{call}\nzzz\n{}\n",
        json!({ "op": "return", "value": 0 })
    );
    let replies = raw(&mut emu, input.as_bytes());
    has(replies[2]["error"].as_str().unwrap(), "not valid JSON");
    assert_eq!(replies[3]["value"], 1);
}

#[test]
fn a_handler_works_inside_many_calls() {
    let pe = pe(&["c3"]).x64();
    let mut emu = pe.emu();
    let at = ask(
        &mut emu,
        json!({ "op": "callback", "handler": 0, "ret": "f64" }),
    )["addr"]
        .clone();
    let one = 1f64.to_bits();
    let requests = [
        json!({ "op": "calls", "addr": at, "ret": "f64", "cases": [[["f64", one]], [["int", 5]]] }),
        json!({ "op": "return", "value": one }),
        json!({ "op": "return", "value": 0 }),
    ];
    let replies = talk(&mut emu, &requests);
    assert_eq!(
        (&replies[0]["regs"]["xmm0"], &replies[0]["regs"]["rcx"]),
        (&json!(one), &json!(one))
    );
    assert_eq!(replies[1]["regs"]["rcx"], 5);
    assert_eq!(replies[2], json!({ "values": [one, 0] }));
}

#[test]
fn the_end_of_the_input_inside_a_handler_is_an_error() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let on = json!({ "op": "on", "target": pe.at(0), "handler": 1 });
    for op in [
        json!({ "op": "call", "addr": pe.at(0) }),
        json!({ "op": "calls", "addr": pe.at(0), "cases": [[], []] }),
    ] {
        let replies = cut(&mut emu, &[on.clone(), op]);
        assert_eq!(replies.len(), 2);
        assert_eq!(replies[1]["handler"], 1);
    }
    assert_eq!(emu.read(pe.at(0), 1).unwrap(), [0xE9]);
}

#[test]
fn an_import_gets_a_handler_by_name() {
    let pe = pe(&["6a05 ff1500244000 c3"]).imports("ext.dll", &["Magic"]);
    let mut emu = pe.emu();
    let requests = [
        json!({ "op": "on", "target": "Ext.dll!Magic", "handler": u64::MAX, "pops": 4 }),
        json!({ "op": "call", "addr": pe.at(0) }),
        json!({ "op": "return", "value": 6 }),
    ];
    let replies = talk(&mut emu, &requests);
    assert_eq!(replies[1]["handler"], u64::MAX);
    assert_eq!(replies[2]["value"], 6);

    // A constant takes the same names, in any of the two fields
    for field in ["target", "addr"] {
        let mut stub = json!({ "op": "stub", "value": 8, "pops": 4 });
        stub[field] = "ext.dll!magic".into();
        let mut count = json!({ "op": "stub_calls" });
        count[field] = "ext.dll!magic".into();
        let replies = talk(
            &mut emu,
            &[stub, json!({ "op": "call", "addr": pe.at(0) }), count],
        );
        assert_eq!(
            (&replies[1]["value"], &replies[2]["count"]),
            (&json!(8), &json!(1))
        );
    }
}

#[test]
fn a_wrong_request_changes_nothing_and_goes_on() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let at = pe.at(0);
    let data = pe.base() + DATA;
    for (request, part) in [
        (json!([]), "a request is a JSON object"),
        (json!({}), "op is missing"),
        (json!({ "op": 5 }), "op is not a text"),
        (
            json!({ "op": "return", "value": 1 }),
            "no handler is running",
        ),
        (json!({ "op": "fail" }), "no handler is running"),
        (json!({ "op": "call" }), "addr is missing"),
        (
            json!({ "op": "call", "addr": 1.5 }),
            "addr is not an address or a name",
        ),
        (
            json!({ "op": "call", "addr": "0x40l000" }),
            "no address is called 0x40l000, which has to be a number",
        ),
        (
            json!({ "op": "call", "addr": at, "args": [["int"]] }),
            "args is not a list of [kind, value]",
        ),
        (
            json!({ "op": "call", "addr": at, "args": [["byte", 1]] }),
            "args is not a list of [kind, value]",
        ),
        (
            json!({ "op": "call", "addr": at, "args": [["f32", 1u64 << 32]] }),
            "args is not a list of [kind, value]",
        ),
        (
            json!({ "op": "call", "addr": at, "args": [["f64", 0.5]] }),
            "args is not a list of [kind, value]",
        ),
        (
            json!({ "op": "call", "addr": at, "conv": "pascal" }),
            "conv is not cdecl, stdcall",
        ),
        (
            json!({ "op": "call", "addr": at, "ret": "void" }),
            "ret is not int, bool, i8 to i64, u8 to u64, f32 or f64",
        ),
        (
            json!({ "op": "call", "addr": at, "seconds": -1 }),
            "seconds is not a number of seconds",
        ),
        (
            json!({ "op": "call", "addr": at, "instructions": -1 }),
            "instructions is not a positive integer",
        ),
        (
            json!({ "op": "call", "addr": at, "trace": 1 }),
            "trace is not true or false",
        ),
        (
            json!({ "op": "call", "addr": at, "cases": [] }),
            "this request has no field called cases",
        ),
        (json!({ "op": "calls", "addr": at }), "cases is missing"),
        (
            json!({ "op": "calls", "addr": at, "cases": [], "trace": true }),
            "has no field called trace",
        ),
        (json!({ "op": "read", "addr": at }), "size is missing"),
        (
            json!({ "op": "read", "addr": at, "size": u64::MAX }),
            "one read takes at most 16 MiB",
        ),
        (
            json!({ "op": "read", "addr": u64::MAX, "size": 2 }),
            "are not all mapped",
        ),
        (
            json!({ "op": "write", "addr": data, "data": "1" }),
            "data is not bytes in hexadecimal",
        ),
        (
            json!({ "op": "write", "addr": data, "data": "0g" }),
            "data is not bytes in hexadecimal",
        ),
        (
            json!({ "op": "write", "addr": data, "data": "\u{e9}" }),
            "data is not bytes in hexadecimal",
        ),
        (
            json!({ "op": "write", "addr": data, "data": "11", "size": 1 }),
            "has no field called size",
        ),
        (
            json!({ "op": "write", "addr": 0, "data": "11" }),
            "are not all mapped",
        ),
        (json!({ "op": "unlock", "addr": at }), "size is missing"),
        (
            json!({ "op": "unlock", "addr": 0x10, "size": 1 }),
            "are not all in the image",
        ),
        (json!({ "op": "alloc", "size": u64::MAX }), "raise --heap"),
        (
            json!({ "op": "label", "addr": 0, "size": 1 }),
            "name is missing",
        ),
        (json!({ "op": "stub", "addr": at }), "value is missing"),
        (
            json!({ "op": "stub", "addr": at, "value": 0, "pops": 65536 }),
            "pops is not a number of bytes",
        ),
        (
            json!({ "op": "stub", "addr": 0, "value": 0 }),
            "no ret found from 0x0",
        ),
        (
            json!({ "op": "stub", "addr": 0, "value": 0, "pops": 0 }),
            "are not all mapped",
        ),
        (json!({ "op": "stub_calls", "addr": at }), "has no stub"),
        (
            json!({ "op": "on", "target": at }),
            "this takes either a handler or the name of a built-in function",
        ),
        (
            json!({ "op": "on", "target": at, "builtin": "strlen", "handler": 1 }),
            "this takes either a handler or the name",
        ),
        (
            json!({ "op": "on", "target": at, "builtin": "strlen", "ret": "int" }),
            "has no field called ret",
        ),
        (
            json!({ "op": "on", "target": at, "builtin": "nothing" }),
            "no built-in function called nothing",
        ),
        (json!({ "op": "on", "handler": 1 }), "target is missing"),
        (
            json!({ "op": "stub", "addr": at, "target": at, "value": 1 }),
            "has no field called addr",
        ),
        (
            json!({ "op": "stub", "target": "a!b", "value": 1 }),
            "doesn't import a!b",
        ),
        (
            json!({ "op": "on", "target": [], "handler": 1 }),
            "target is not an address or a name",
        ),
        (
            json!({ "op": "on", "target": "b", "handler": 1 }),
            "no address is called b",
        ),
        (
            json!({ "op": "on", "target": "a!b", "handler": 1 }),
            "doesn't import a!b",
        ),
        (
            json!({ "op": "callback" }),
            "this takes either a handler or the name of a built-in function",
        ),
        (
            json!({ "op": "callback", "handler": 1, "builtin": "strlen" }),
            "this takes either a handler or the name",
        ),
        (
            json!({ "op": "callback", "builtin": "strlen", "ret": "f64" }),
            "has no field called ret",
        ),
        (
            json!({ "op": "callback", "builtin": "nothing" }),
            "no built-in function called nothing",
        ),
        (
            json!({ "op": "snapshot", "id": 1 }),
            "has no field called id",
        ),
        (
            json!({ "op": "restore", "id": 1 }),
            "there is no snapshot 1",
        ),
        (json!({ "op": "forget", "id": 1 }), "there is no snapshot 1"),
        (json!({ "op": "stop" }), "there is no request called stop"),
    ] {
        error(&mut emu, request, part);
    }
    assert_eq!(dword(&emu, data), 0);
    assert_eq!(emu.read(at, 1).unwrap(), [0xC3]);
    assert!(emu.stubbed().unwrap().is_empty());
}

#[test]
fn lines_that_are_not_json_get_a_reply_each() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let deep = "[".repeat(100_000);
    let input = [
        b"\n{\"op\":\xFF}\n\0\n{\"op\":\"names\"\n".as_slice(),
        deep.as_bytes(),
        b"\n{\"op\":\"names\"}",
    ]
    .concat();
    let replies = raw(&mut emu, &input);
    assert_eq!(replies.len(), 6);
    for reply in &replies[..5] {
        has(
            reply["error"].as_str().unwrap(),
            "the request is not valid JSON",
        );
    }
    assert_eq!(replies[5], json!({ "names": [] }));
}

#[test]
fn a_line_that_is_too_long_is_skipped() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let limit = 33 << 20;
    for (spaces, fits) in [
        (limit - 14, true),
        (limit - 13, false),
        (limit + (1 << 17), false),
    ] {
        let line = io::repeat(b' ').take(spaces);
        let mut input =
            BufReader::new(line.chain(&b"{\"op\":\"names\"}\n{\"op\":\"imports\"}\n"[..]));
        let mut output = Vec::new();
        serve(&mut emu, &mut input, &mut output).unwrap();
        let text = String::from_utf8(output).unwrap();
        let replies: Vec<_> = text.lines().skip(1).collect();
        let first = if fits {
            r#"{"names":[]}"#
        } else {
            r#"{"error":"a request takes at most 33 MiB"}"#
        };
        assert_eq!(replies, [first, r#"{"imports":{}}"#], "{spaces}");
    }
}

#[test]
fn a_request_has_a_limit_of_values() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    // The object, its fields after the first one and the list come before the cases
    let around = 4;
    for (values, fits) in [((1 << 20) - around, true), ((1 << 20) - around + 1, false)] {
        // Nothing runs, because the last case isn't a list
        let cases = format!("{}0", "0,".repeat(values));
        let request = format!(
            "{{\"op\":\"calls\",\"addr\":{},\"cases\":[{cases}]}}\n",
            pe.at(0)
        );
        let replies = raw(&mut emu, request.as_bytes());
        let text = replies[0]["error"].as_str().unwrap();
        let expected = if fits {
            "cases is not a list of lists of arguments"
        } else {
            "a request has at most 1048576 values, send its cases in parts"
        };
        assert_eq!((replies.len(), text), (1, expected));
    }
}

#[test]
fn an_output_that_closes_ends_the_session() {
    struct Closed(usize);
    impl io::Write for Closed {
        fn write(&mut self, data: &[u8]) -> io::Result<usize> {
            if self.0 == 0 {
                return Err(io::ErrorKind::BrokenPipe.into());
            }
            self.0 -= usize::from(data.ends_with(b"\n"));
            Ok(data.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let on = json!({ "op": "on", "target": pe.at(0), "handler": 1 });
    let input = format!("{on}\n{}\n", json!({ "op": "call", "addr": pe.at(0) }));
    for lines in 0..3 {
        let result = serve(&mut emu, &mut input.as_bytes(), &mut Closed(lines));
        assert!(
            matches!(result, Err(Error::Io(e)) if e.kind() == io::ErrorKind::BrokenPipe),
            "{lines}"
        );
    }
}

#[test]
fn a_handler_calls_the_program() {
    // f0 calls the handler, f2 divides, and f3 calls the handler again
    let pe = pe(&[
        "e83b000000 40 c3",
        "c3",
        "8b442404 31d2 f7742408 c3",
        "e87bffffff c3",
    ]);
    let mut emu = pe.emu();
    let on = json!({ "op": "on", "target": pe.at(1), "handler": 1 });
    let call = |index| json!({ "op": "call", "addr": pe.at(index) });
    let divide = |by| json!({ "op": "call", "addr": pe.at(2), "args": [["int", 12], ["int", by]] });
    let give = |value| json!({ "op": "return", "value": value });
    let requests = [
        on,
        call(0),
        divide(4),
        divide(0),
        call(3),
        divide(2),
        give(30),
        give(40),
        call(0),
        call(3),
    ];
    let mut traced = divide(2);
    traced["trace"] = true.into();
    let replies = cut(&mut emu, &[&requests[..], &[traced]].concat());
    let value = |index: usize| &replies[index]["value"];
    assert_eq!((&replies[1]["handler"], value(2)), (&json!(1), &json!(3)));
    has(replies[3]["fault"].as_str().unwrap(), "division error");
    assert_eq!((&replies[4]["handler"], value(5)), (&json!(1), &json!(6)));
    // The first answer is for the inner call, and the second one for the outer
    assert_eq!((value(6), value(7)), (&json!(30), &json!(41)));
    // Then the input ends inside two handlers
    assert_eq!(
        (&replies[8]["handler"], &replies[9]["handler"]),
        (&json!(1), &json!(1))
    );
    has(
        replies[10]["error"].as_str().unwrap(),
        "belong to the outer call",
    );
    assert_eq!(replies.len(), 11);
}
