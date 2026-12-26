"""Tests for bin/kismet-trace against a small blueprint export built here.

The export imitates what CUE4Parse writes with ReadScriptData set, with an
ExecuteUbergraph function holding two events, the stubs that call it and a
plain function. Run with `python3 -m unittest discover -s tests`.
"""
import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
KISMET_TRACE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "kismet-trace")
UBER = "ExecuteUbergraph_BP_Door"


def var(name, token="EX_LocalVariable"):
    return {"Token": token, "Variable": {"Type": "BoolProperty", "Name": name}}


def field(name, owner=f"Function'BP_Door_C:{UBER}'"):
    """A property reference as CUE4Parse writes it from UE 4.25, when it resolves the owner."""
    return {"Owner": {"ObjectName": owner, "ObjectPath": "BP_Door.0"},
            "Property": {"Type": "BoolProperty", "Name": name, "Flags": "RF_Public"}}


def path(name):
    """A property reference from UE 4.25 whose owner CUE4Parse can't resolve."""
    return {"Path": [name], "ResolvedOwner": {"ObjectName": "Class'Actor'", "ObjectPath": "/Script/Engine"}}


def func(name, cls="KismetSystemLibrary"):
    return {"ObjectName": f"Function'{cls}:{name}'", "ObjectPath": "/Script/Engine"}


def call(name, *params, token="EX_FinalFunction"):
    return {"Token": token, "Function": func(name), "Parameters": list(params)}


def string(text):
    return {"Token": "EX_StringConst", "Value": text}


def at(index, statement):
    return dict(statement, StatementIndex=index)


def latent(resume):
    return {"Token": "EX_StructConst", "Struct": {"ObjectName": "ScriptStruct'LatentActionInfo'"},
            "Properties": [{"Token": "EX_SkipOffsetConst", "Value": resume}, {"Token": "EX_IntConst", "Value": 7},
                           {"Token": "EX_NameConst", "Value": UBER}, {"Token": "EX_Self"}]}


def stub(name, offset):
    return {"Type": "Function", "Name": name, "ScriptBytecode": [
        at(0, {"Token": "EX_VirtualFunction", "Function": UBER,
               "Parameters": [{"Token": "EX_IntConst", "Value": offset}]}),
        at(19, {"Token": "EX_Return", "Expression": {"Token": "EX_Nothing"}}),
        at(21, {"Token": "EX_EndOfScript"}),
    ]}


EXPORTS = [
    {"Type": "Function", "Name": UBER, "ScriptBytecode": [
        # OnOpen starts at 0.
        at(0, {"Token": "EX_Let", "Variable": var("Count"), "Expression": {"Token": "EX_IntConst", "Value": 1}}),
        at(10, {"Token": "EX_PushExecutionFlow", "PushingAddress": 40}),
        at(15, {"Token": "EX_JumpIfNot", "CodeOffset": 30, "BooleanExpression": var("bLocked")}),
        at(25, call("PrintString", {"Token": "EX_Self"}, string("locked"))),
        at(28, {"Token": "EX_PopExecutionFlow"}),
        at(30, call("PrintString", {"Token": "EX_Self"}, string("open"))),
        at(35, {"Token": "EX_PopExecutionFlow"}),
        at(40, {"Token": "EX_CallMulticastDelegate", "FunctionName": "OnDoorOpened__DelegateSignature",
                "Delegate": var("OnDoorOpened", "EX_InstanceVariable"), "Parameters": []}),
        at(45, call("Delay", {"Token": "EX_Self"}, {"Token": "EX_FloatConst", "Value": 2.0}, latent(60))),
        at(50, {"Token": "EX_PopExecutionFlow"}),
        # OnClose starts at 55.
        at(55, {"Token": "EX_Jump", "CodeOffset": 70}),
        at(60, call("PrintString", {"Token": "EX_Self"}, string("delay done"))),
        at(63, {"Token": "EX_PopExecutionFlow"}),
        at(70, {"Token": "EX_LetBool", "Variable": var("bClosed", "EX_InstanceVariable"), "Expression": {"Token": "EX_True"}}),
        at(75, {"Token": "EX_PopExecutionFlow"}),
        at(80, {"Token": "EX_Return", "Expression": {"Token": "EX_Nothing"}}),
        at(82, {"Token": "EX_EndOfScript"}),
    ]},
    stub("OnOpen", 0),
    stub("OnClose", 55),
    {"Type": "Function", "Name": "PickSound", "ScriptBytecode": [
        at(0, {"Token": "EX_Let", "Variable": var("Sound"), "Expression": {
            "Token": "EX_SwitchValue", "IndexTerm": var("State"), "EndGotoOffset": 40,
            "Cases": [{"CaseIndexValueTerm": {"Token": "EX_ByteConst", "Value": 0}, "NextOffset": 20,
                       "CaseTerm": string("creak")}],
            "DefaultTerm": string("none")}}),
        at(45, {"Token": "EX_Return", "Expression": var("Sound")}),
        at(50, {"Token": "EX_EndOfScript"}),
    ]},
]


def run(*args):
    env = dict(os.environ, PYTHONIOENCODING="utf-8")
    r = subprocess.run([sys.executable, KISMET_TRACE, *args], capture_output=True, env=env, timeout=60)
    # Windows writes text-mode output with CRLF.
    return (r.returncode, r.stdout.decode("utf-8").replace("\r\n", "\n"),
            r.stderr.decode("utf-8").replace("\r\n", "\n"))


class KismetTraceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.path = os.path.join(cls.tmp.name, "BP_Door.uasset.json")
        with open(cls.path, "w", encoding="utf-8") as fh:
            json.dump(EXPORTS, fh)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def ok(self, *args):
        code, out, err = run(*args)
        self.assertEqual(code, 0, err)
        return out

    def write(self, name, exports):
        path = os.path.join(self.tmp.name, name)
        with open(path, "w", encoding="utf-8") as fh:
            json.dump(exports, fh)
        return path

    def test_events(self):
        self.assertEqual(self.ok("events", self.path), "       0 OnOpen\n      55 OnClose\n")

    def test_list_marks_entries_and_renders_statements(self):
        out = self.ok("list", self.path)
        for line in ("  ---- entry 0: OnOpen", "  [0] Count = 1", "  [15] if not (bLocked) goto 30",
                     "  [25] PrintString(self, 'locked')",
                     "  [40] OnDoorOpened.Broadcast()", "  ---- entry 55: OnClose", "  [70] bClosed = true",
                     "  [0] Sound = switch(State) {0: 'creak', default: 'none'}"):
            self.assertIn(line, out)

    def incomplete(self, *args):
        """The output of a command that prints what there is and exits with 1, and its messages."""
        code, out, err = run(*args)
        self.assertEqual(code, 1, err)
        self.assertNotIn("Traceback", err)
        return out, err

    def test_unknown_token_is_shown_not_dropped_and_is_a_failure(self):
        exports = copy.deepcopy(EXPORTS)
        exports[3]["ScriptBytecode"].insert(1, at(40, {"Token": "EX_FutureToken", "Payload": 1}))
        uber = next(s for s in exports[0]["ScriptBytecode"] if s["StatementIndex"] == 70)
        uber["Expression"] = {"Token": "EX_OtherToken", "Value": 2}
        path = self.write("future.json", exports)
        out, err = self.incomplete("list", path, "PickSound")
        self.assertIn("  [40] <EX_FutureToken ['Payload']>\n  [45] return Sound\n", out)
        self.assertIn(": 1 expressions aren't understood and show as <EX_...>", err)
        self.assertIn("of the kinds EX_FutureToken\n", err)
        self.assertIn(": 2 expressions aren't understood", self.incomplete("list", path)[1])
        out, err = self.incomplete("follow", path, "OnClose")
        self.assertIn("   [70] bClosed = <EX_OtherToken ['Value']>\n   [75] end\n", out)
        self.assertIn("of the kinds EX_OtherToken\n", err)
        # events renders no statement, so nothing of its list is missing.
        self.assertEqual(run("events", path), (0, "       0 OnOpen\n      55 OnClose\n", ""))

    def test_a_reference_that_was_not_resolved_is_a_failure(self):
        # CUE4Parse writes null for a function or a property that it doesn't find in the packages mounted.
        exports = copy.deepcopy(EXPORTS)
        door = {"Token": "EX_LocalVariable", "Variable": "Door"}
        lost = [at(40, {**call("Lost", string("x")), "Function": None}),
                at(41, {"Token": "EX_Let", "Variable": {"Token": "EX_LocalVariable", "Variable": None},
                        "Expression": {"Token": "EX_ObjectConst", "Value": None}}),
                at(42, {"Token": "EX_Let", "Variable": door,
                        "Expression": {"Token": "EX_DynamicCast", "InterfaceClass": None, "Target": door}}),
                at(43, {"Token": "EX_Let", "Variable": {"Token": "EX_StructMemberContext", "Property": None,
                                                        "StructExpression": door},
                        "Expression": {"Token": "EX_PropertyConst", "Property": None}}),
                at(44, {"Token": "EX_LetValueOnPersistentFrame", "DestinationProperty": None,
                        "AssignmentExpression": {"Token": "EX_StructConst", "Struct": None, "Properties": []}})]
        exports[3]["ScriptBytecode"][1:1] = lost
        path = self.write("lost.json", exports)
        out, err = self.incomplete("list", path, "PickSound")
        self.assertIn("  [40] <unresolved>('x')\n  [41] <unresolved> = <unresolved>\n  [42] Door = cast<<unresolved>>(Door)\n"
                      "  [43] Door.<unresolved> = <unresolved>\n  [44] <unresolved> = <unresolved>{}\n", out)
        self.assertIn(": 8 expressions refer to something that CUE4Parse didn't find, shown as <unresolved>", err)

    def test_a_reference_without_a_name_is_not_resolved(self):
        # The path of a property can be empty, and a function called by name can have Unreal's empty name.
        owner = {"ObjectName": "Class'Door'", "ObjectPath": "/Script/Game"}
        exports = copy.deepcopy(EXPORTS)
        exports[3]["ScriptBytecode"][1:1] = [
            at(40, {"Token": "EX_Let", "Variable": {"Token": "EX_LocalVariable", "Variable": {"Path": [], "ResolvedOwner": owner}},
                    "Expression": {"Token": "EX_NoObject"}}),
            at(41, {**call("None"), "Token": "EX_VirtualFunction", "Function": "None"})]
        out, err = self.incomplete("list", self.write("empty-name.json", exports), "PickSound")
        self.assertIn("  [40] <unresolved> = None\n  [41] <unresolved>()\n", out)
        self.assertIn(": 2 expressions refer to something that CUE4Parse didn't find", err)

    def test_follow_branches_flow_stack_and_latent_resume(self):
        out = self.ok("follow", self.path, "OnOpen")
        self.assertEqual(out, "\n".join([
            "",
            "######## OnOpen @ 0",
            "-- path from 0",
            "   [0] Count = 1",
            "   [15] if not (bLocked) -> branch 30",
            "   [25] PrintString(self, 'locked')",
            "   [40] OnDoorOpened.Broadcast()",
            f"   [45] Delay(self, 2.0, LatentActionInfo{{60, 7, '{UBER}', self}})",
            "   [50] end",
            "  -- branch from 30",
            "     [30] PrintString(self, 'open')",
            "     (continues as already shown at 40)",
            "  -- resumes later from 60",
            "     [60] PrintString(self, 'delay done')",
            "     [63] end",
            "",
        ]))

    def test_follow_by_part_of_a_name_or_an_offset(self):
        for event in ("Close", "55"):
            out = self.ok("follow", self.path, event)
            self.assertIn("   [70] bClosed = true\n   [75] end", out)

    def test_hide(self):
        out = self.ok("follow", self.path, "OnOpen", "--hide", "PrintString")
        self.assertNotIn("PrintString", out)
        self.assertIn("   [40] OnDoorOpened.Broadcast()", out)

    def test_ambiguous_event(self):
        code, _, err = run("follow", self.path, "On")
        self.assertEqual(code, 1)
        self.assertIn("'On' matches 2 events", err)

    def test_input_that_is_wrong_ends_with_a_message(self):
        statement = at(0, {"Token": "EX_Let", "Variable": var("Count"), "Expression": 5})
        missing = [{"Type": "Function", "Name": "F", "ScriptBytecode": [at(0, {"Token": "EX_Jump"})]}]
        # json.dump can't write this depth either, so the text is built here.
        deep = os.path.join(self.tmp.name, "deep.json")
        with open(deep, "w", encoding="utf-8") as fh:
            fh.write('[{"Type": "Function", "Name": "F", "ScriptBytecode": '
                     + '[{"Token": "EX_Return", "Expression": ' * 100000 + "1" + "}]" * 100000 + "}]")
        cases = [("is not a regular expression", ["list", self.path, "--hide", "("]),
                 ("not in the form CUE4Parse writes", ["list", self.write("wrong.json", missing)]),
                 ("nested too deep to read", ["list", deep])]
        for message, args in cases:
            with self.subTest(message):
                code, _, err = run(*args)
                self.assertIn(code, (1, 2), err)
                self.assertNotIn("Traceback", err)
                self.assertIn(message, err)

    def test_native_function_is_skipped(self):
        native = {"Type": "Function", "Name": "Native", "FunctionFlags": "FUNC_Final | FUNC_Native | FUNC_Public"}
        path = self.write("native.json", EXPORTS + [native])
        self.assertEqual(run("list", path), run("list", self.path))
        self.assertEqual(run("events", path), (0, "       0 OnOpen\n      55 OnClose\n", ""))

    def test_function_that_was_not_read_to_the_end(self):
        # CUE4Parse writes the statements it read before it failed, or no bytecode when it read none.
        cut = "(CUE4Parse didn't read the function past here)"
        uber, *others = copy.deepcopy(EXPORTS)
        del uber["ScriptBytecode"][4:]
        empty = {"Type": "Function", "Name": "Empty\x1b", "FunctionFlags": "FUNC_Public | FUNC_BlueprintEvent"}
        path = self.write("cut.json", [uber, *others, empty])
        for command in ("list", "events", "follow"):
            _, err = self.incomplete(command, path, *["OnOpen"] * (command == "follow"))
            self.assertIn("CUE4Parse didn't read 2 of 5 functions to the end", err)
            self.assertIn("the others can be wrong too (check EGAME)", err)
            self.assertIn(f": {UBER}, Empty\\x1b\n", err)
        listed = self.incomplete("list", path)[0]
        self.assertEqual(listed.count(cut), 2)
        self.assertIn(f"  [25] PrintString(self, 'locked')\n  {cut}\n", listed)
        self.assertIn(f"=== Empty\\x1b\n  {cut}\n", listed)
        self.assertIn(f"   [25] PrintString(self, 'locked')\n   {cut}\n", self.incomplete("follow", path, "OnOpen")[0])
        # A function read whole still comes with the status of the others, which can mean that it is wrong.
        self.assertIn("[0] Sound = ", self.incomplete("list", path, "PickSound")[0])

    def test_events_says_when_a_stub_may_be_missing(self):
        # A stub that wasn't read has no offset to list, so the list itself has to say it is partial.
        note = "(CUE4Parse didn't read every function, so events can be missing from this list)\n"
        stubs = copy.deepcopy(EXPORTS)
        next(f for f in stubs if f["Name"] == "OnClose").pop("ScriptBytecode")
        out, _ = self.incomplete("events", self.write("stub.json", stubs))
        self.assertEqual(out, "       0 OnOpen\n" + note)
        uber = copy.deepcopy(EXPORTS)
        del uber[0]["ScriptBytecode"][4:]
        self.assertNotIn(note, self.incomplete("events", self.write("uber.json", uber))[0])

    def test_only_the_first_functions_that_were_not_read_are_named(self):
        path = self.write("many.json", EXPORTS + [{"Type": "Function", "Name": f"F{i}"} for i in range(8)])
        self.assertIn(": F0, F1, F2, F3, F4 and 3 more\n", run("events", path)[2])

    def test_jump_to_an_offset_that_is_not_a_statement(self):
        for target, shown in ((71, "71"), ("\x1b[2J", "'\\x1b[2J'"), ([1], "[1]"), (None, "None")):
            with self.subTest(target=target):
                exports = copy.deepcopy(EXPORTS)
                jump = next(s for s in exports[0]["ScriptBytecode"] if s["StatementIndex"] == 55)
                jump["CodeOffset"] = target
                # Reached by both events asked for, and counted once.
                out, err = self.incomplete("follow", self.write("badjump.json", exports), "OnClose", "OnClose")
                self.assertEqual(out.count(f"   {shown} is not a statement offset, not followed\n"), 2)
                self.assertIn(f": follow reached 1 offsets that aren't statements, so paths are missing, the first "
                              f"{shown}\n", err)
                self.assertEqual(err.count("\n"), 1)
                self.assertNotIn("\x1b", out + err)

    def test_branch_target_from_the_file_is_escaped(self):
        exports = copy.deepcopy(EXPORTS)
        branch = next(s for s in exports[0]["ScriptBytecode"] if s["StatementIndex"] == 15)
        branch["CodeOffset"] = "\x1b]0;x\x07"
        out, err = self.incomplete("follow", self.write("badbranch.json", exports), "OnOpen")
        self.assertNotIn("\x1b", out + err)
        self.assertIn("-> branch '\\x1b]0;x\\x07'", out)

    def test_event_names_in_errors_are_escaped(self):
        path = self.write("esc.json", EXPORTS + [stub("On\x1b[31mRed", 0)])
        code, _, err = run("follow", path, "On")
        self.assertEqual(code, 1)
        self.assertNotIn("\x1b", err)
        self.assertIn("On\\x1b[31mRed", err)

    def test_property_references_of_ue_4_25_and_later(self):
        exports = [{"Type": "Function", "Name": "F", "ScriptBytecode": [
            at(0, {"Token": "EX_Let", "Variable": {"Token": "EX_LocalVariable", "Variable": field("bOpen")},
                   "Expression": {"Token": "EX_InstanceVariable", "Variable": path("bReady")}}),
            at(10, {"Token": "EX_LetValueOnPersistentFrame", "DestinationProperty": field("Count"),
                    "AssignmentExpression": {"Token": "EX_StructMemberContext", "Property": path("X"),
                                             "StructExpression": {"Token": "EX_LocalVariable",
                                                                  "Variable": field("Where")}}}),
            at(20, {"Token": "EX_Return", "Expression": {"Token": "EX_Nothing"}}),
            at(22, {"Token": "EX_EndOfScript"}),
        ]}]
        out = self.ok("list", self.write("fieldpath.json", exports))
        self.assertIn("  [0] bOpen = bReady\n", out)
        self.assertIn("  [10] Count = Where.X\n", out)

    def test_constants_whose_value_is_an_expression(self):
        level = {"Token": "EX_SoftObjectConst", "Value": string("/Game/Maps/Cave.Cave")}
        texts = [
            {"SourceString": string("Open"), "KeyString": string("7B2A51C4"), "Namespace": string("Door")},
            {"StringTableAsset": {"ObjectName": "StringTable'ST_UI'", "ObjectPath": "/Game/ST_UI"},
             "TableIdString": string("/Game/ST_UI.ST_UI"), "KeyString": string("Locked")},
            {"SourceString": string("Exit")},
            {"SourceString": ""},
        ]
        transform = {"Rotation": {"X": 0.0, "Y": 0.0, "Z": 0.0, "W": 1.0, "IsNormalized": True},
                     "Translation": {"X": 1.0, "Y": 2.0, "Z": 3.0}, "Scale3D": {"X": 1.0, "Y": 1.0, "Z": 1.0},
                     "IsRotationNormalized": True}
        exports = [{"Type": "Function", "Name": "F", "ScriptBytecode": [
            at(0, call("OpenLevel", level)),
            at(10, call("Show", *({"Token": "EX_TextConst", "Value": v} for v in texts))),
            at(20, call("Spawn", {"Token": "EX_TransformConst", "Value": transform})),
            at(30, {"Token": "EX_EndOfScript"}),
        ]}]
        out = self.ok("list", self.write("consts.json", exports))
        self.assertIn("  [0] OpenLevel('/Game/Maps/Cave.Cave')\n", out)
        self.assertIn("  [10] Show(NSLOCTEXT('Door', '7B2A51C4', 'Open'), LOCTABLE('/Game/ST_UI.ST_UI', 'Locked'), "
                      "'Exit', '')\n", out)
        self.assertIn("  [20] Spawn(Transform(rotation (0.0, 0.0, 0.0, 1.0), translation (1.0, 2.0, 3.0), "
                      "scale (1.0, 1.0, 1.0)))\n", out)

    def test_event_with_many_parameters(self):
        # The stub copies each parameter before it calls the ubergraph.
        for copy_token in ("EX_LetValueOnPersistentFrame", "EX_LetBool"):
            with self.subTest(copy_token=copy_token):
                big = stub("OnHit", 55)
                copies = [at(i, {"Token": copy_token, "DestinationProperty": field(f"P{i}"),
                                 "Variable": var(f"P{i}"), "AssignmentExpression": var(f"Arg{i}"),
                                 "Expression": var(f"Arg{i}")}) for i in range(1, 21)]
                big["ScriptBytecode"][:0] = copies
                path = self.write("bigstub.json", EXPORTS + [big])
                self.assertIn("      55 OnHit\n", self.ok("events", path))
                self.assertIn("   [70] bClosed = true", self.ok("follow", path, "OnHit"))

    def test_follow_keeps_the_flow_stack_when_it_reaches_shown_code(self):
        # A sequence whose two outputs reach the same node: the branch arrives
        # at 40 with 80 pushed, so 80 runs after the pop at 55.
        exports = [
            {"Type": "Function", "Name": UBER, "ScriptBytecode": [
                at(15, {"Token": "EX_JumpIfNot", "CodeOffset": 60, "BooleanExpression": var("bArmed")}),
                at(29, call("PrintString", string("armed"))),
                at(40, call("PrintString", string("shared"))),
                at(55, {"Token": "EX_PopExecutionFlow"}),
                at(60, {"Token": "EX_PushExecutionFlow", "PushingAddress": 80}),
                at(65, {"Token": "EX_Jump", "CodeOffset": 40}),
                at(80, call("PrintString", string("cleanup"))),
                at(95, {"Token": "EX_PopExecutionFlow"}),
                at(96, {"Token": "EX_EndOfScript"}),
            ]},
            stub("OnHit", 15),
        ]
        out = self.ok("follow", self.write("shared.json", exports), "OnHit")
        self.assertEqual(out, "\n".join([
            "",
            "######## OnHit @ 15",
            "-- path from 15",
            "   [15] if not (bArmed) -> branch 60",
            "   [29] PrintString('armed')",
            "   [40] PrintString('shared')",
            "   [55] end",
            "  -- branch from 60",
            "     (continues as already shown at 40)",
            "     [55] pop -> 80, from this path's flow stack",
            "     [80] PrintString('cleanup')",
            "     [95] end",
            "",
        ]))

    def test_follow_shows_where_a_path_resumes_in_code_already_shown(self):
        # When bFlag is false the path pushes 60 instead of 50, so it runs Log('B') without Log('A').
        exports = [{"Type": "Function", "Name": UBER, "ScriptBytecode": [
            at(0, {"Token": "EX_JumpIfNot", "CodeOffset": 20, "BooleanExpression": var("bFlag")}),
            at(5, {"Token": "EX_PushExecutionFlow", "PushingAddress": 50}),
            at(10, {"Token": "EX_Jump", "CodeOffset": 40}),
            at(20, {"Token": "EX_PushExecutionFlow", "PushingAddress": 60}),
            at(25, {"Token": "EX_Jump", "CodeOffset": 40}),
            at(40, {"Token": "EX_PopExecutionFlow"}),
            at(50, call("Log", string("A"))),
            at(55, {"Token": "EX_Jump", "CodeOffset": 60}),
            at(60, call("Log", string("B"))),
            at(65, {"Token": "EX_Return", "Expression": {"Token": "EX_Nothing"}}),
            at(67, {"Token": "EX_EndOfScript"}),
        ]}, stub("OnHit", 0)]
        out = self.ok("follow", self.write("resume.json", exports), "OnHit")
        self.assertIn("  -- branch from 20\n     (continues as already shown at 40)\n"
                      "     [40] pop -> 60, from this path's flow stack\n     (continues as already shown at 60)\n", out)

    def test_paths_that_differ_only_in_where_they_resume_print_differently(self):
        # Two entries reach a shared block with different addresses pushed, directly or through a
        # branch that a condition inside the block queues. The output has to tell them apart.
        def program(dest, second_branch, conditional):
            pop = ({"Token": "EX_PopExecutionFlowIfNot", "BooleanExpression": var("bThird")}
                   if conditional else {"Token": "EX_PopExecutionFlow"})
            resume = [at(47 if second_branch else 40, pop)]
            if conditional:
                resume.append(at(48, {"Token": "EX_Jump", "CodeOffset": 70}))
            shared = ([at(40, {"Token": "EX_JumpIfNot", "CodeOffset": 47, "BooleanExpression": var("bOther")}),
                       at(45, {"Token": "EX_Jump", "CodeOffset": 70}), *resume]
                      if second_branch else resume)
            return [{"Type": "Function", "Name": UBER, "ScriptBytecode": [
                at(0, {"Token": "EX_JumpIfNot", "CodeOffset": 20, "BooleanExpression": var("bFlag")}),
                at(5, {"Token": "EX_PushExecutionFlow", "PushingAddress": 50}),
                at(10, {"Token": "EX_Jump", "CodeOffset": 40}),
                at(20, {"Token": "EX_PushExecutionFlow", "PushingAddress": dest}),
                at(25, {"Token": "EX_Jump", "CodeOffset": 40}),
                *shared,
                at(50, call("Log", string("A"))),
                at(55, {"Token": "EX_Jump", "CodeOffset": 60}),
                at(60, call("Log", string("B"))),
                at(65, {"Token": "EX_Return", "Expression": {"Token": "EX_Nothing"}}),
                at(70, {"Token": "EX_Return", "Expression": {"Token": "EX_Nothing"}}),
                at(72, {"Token": "EX_EndOfScript"}),
            ]}, stub("OnHit", 0)]

        for second_branch in (False, True):
            for conditional in (False, True):
                with self.subTest(second_branch=second_branch, conditional=conditional):
                    same, other = (
                        self.ok("follow", self.write(f"resume{dest}.json", program(dest, second_branch, conditional)), "OnHit")
                        for dest in (50, 60)
                    )
                    self.assertNotEqual(same, other)
                    condition = "if not (bThird) " if conditional else ""
                    self.assertIn(f"{condition}pop -> 60, from this path's flow stack", other)

    def test_follow_that_stops_at_the_limit_is_a_failure(self):
        # A chain longer than the limit, and one that ends on the last statement allowed.
        def chain(length):
            code = [at(i, call("Log", string("x"))) for i in range(length - 1)]
            code.append(at(length - 1, {"Token": "EX_Return", "Expression": {"Token": "EX_Nothing"}}))
            return [{"Type": "Function", "Name": UBER, "ScriptBytecode": code + [at(length, {"Token": "EX_EndOfScript"})]},
                    stub("OnHit", 0)]

        self.assertNotIn("stopped", self.ok("follow", self.write("fits.json", chain(20000)), "OnHit"))
        out, err = self.incomplete("follow", self.write("long.json", chain(20001)), "OnHit", "0")
        self.assertEqual(out.count("(stopped after 20000 statements, so paths are missing)\n"), 2)
        self.assertIn("so paths are missing from 2 of the events, the first OnHit\n", err)
        self.assertEqual(err.count("\n"), 1)
        # The limit is reached right where a path ends, with a branch still to follow.
        branch = chain(20000)
        branch[0]["ScriptBytecode"][0] = at(0, {"Token": "EX_JumpIfNot", "CodeOffset": 20000,
                                                "BooleanExpression": {"Token": "EX_True"}})
        self.assertIn("(stopped after 20000", self.incomplete("follow", self.write("branch.json", branch), "OnHit")[0])

    def test_a_native_function_asked_for_is_said(self):
        native = {"Type": "Function", "Name": "Native", "FunctionFlags": "FUNC_Native | FUNC_Public"}
        path = self.write("native.json", EXPORTS + [native])
        code, out, err = run("list", path, "Native")
        self.assertEqual((code, out), (0, ""), err)
        self.assertIn("1 of the functions asked for are native and have no bytecode in the export, the first Native\n", err)
        self.assertEqual(run("list", path)[2], "")

    def test_a_function_that_calls_another_is_not_taken_for_an_event(self):
        other = {"Type": "Function", "Name": "Helper", "ScriptBytecode": [
            at(0, call("PrintString", string("x"))), at(9, {"Token": "EX_EndOfScript"})]}
        self.ok("events", self.write("helper.json", EXPORTS + [other]))
        # A function that wasn't read to the end is said once, as such.
        odd = stub("OnKick", 55)
        odd["ScriptBytecode"].insert(0, at(1, call("PrintString", string("kick"))))
        odd["ScriptBytecode"].pop()
        _, err = self.incomplete("events", self.write("cut-odd.json", EXPORTS + [odd]))
        self.assertNotIn("without the form of an event stub", err)

    def test_events_that_cannot_all_be_told_are_a_failure(self):
        other = {"Type": "Function", "Name": "ExecuteUbergraph_BP_Window", "ScriptBytecode": [
            at(0, {"Token": "EX_EndOfScript"})]}
        _, err = self.incomplete("events", self.write("two.json", EXPORTS + [other]))
        self.assertIn(f"the export has 2 ExecuteUbergraph functions and only {UBER} is followed", err)
        # A function that does more than a stub does before it calls the ubergraph.
        odd = stub("OnKick", 55)
        odd["ScriptBytecode"].insert(0, at(1, call("PrintString", string("kick"))))
        out, err = self.incomplete("events", self.write("odd.json", EXPORTS + [odd]))
        self.assertEqual(out, "       0 OnOpen\n      55 OnClose\n")
        self.assertIn("1 functions call ExecuteUbergraph_BP_Door without the form of an event stub, so they aren't "
                      "listed as events, the first OnKick\n", err)

    def test_a_resume_that_cannot_be_followed_is_said(self):
        for target, shown in ((71, "71"), ([1], "[1]"), (-1, None)):
            with self.subTest(target=target):
                exports = copy.deepcopy(EXPORTS)
                delay = next(s for s in exports[0]["ScriptBytecode"] if s["StatementIndex"] == 45)
                delay["Parameters"][2] = latent(target)
                code, out, err = run("follow", self.write("resume-bad.json", exports), "OnOpen")
                if shown:
                    self.assertEqual(code, 1, err)
                    self.assertIn(f"   [45] resumes later at {shown}, which is not a statement offset, not followed\n", out)
                    self.assertIn(f": follow reached 1 offsets that aren't statements, so paths are missing, the first "
                                  f"{shown}\n", err)
                else:  # -1 is a latent action with nothing to run afterwards
                    self.assertEqual((code, err), (0, ""))
                    self.assertNotIn("resumes later", out)
                self.assertNotIn("-- resumes later", out)

    def test_a_computed_jump_is_said_and_is_not_a_failure(self):
        jump = {"Token": "EX_ComputedJump", "CodeOffsetExpression": {"Token": "EX_LocalVariable", "Variable": "EntryPoint"}}
        code = [at(0, {"Token": "EX_JumpIfNot", "CodeOffset": 10, "BooleanExpression": {"Token": "EX_True"}}),
                at(5, jump), at(10, jump), at(15, {"Token": "EX_EndOfScript"})]
        path = self.write("computed.json", [{"Type": "Function", "Name": UBER, "ScriptBytecode": code}, stub("OnHit", 0)])
        status, out, err = run("follow", path, "OnHit", "OnHit")
        self.assertEqual(status, 0, err)
        self.assertEqual(out.count("goto (EntryPoint) (target computed at run time, not followed)\n"), 4)
        self.assertEqual(err, f"kismet-trace: {path}: follow didn't follow 2 computed jumps, whose targets are only known "
                              "when the game runs\n")
        self.assertEqual(run("list", path)[2], "")

    def test_ubergraph_without_bytecode(self):
        # CUE4Parse leaves out the bytecode of a function it fails to read.
        exports = [{"Type": "Function", "Name": UBER}] + EXPORTS[1:]
        path = self.write("nouber.json", exports)
        self.assertIn("ExecuteUbergraph_BP_Door(0)", self.incomplete("list", path, "OnOpen")[0])
        self.assertEqual(self.incomplete("events", path)[0], "       0 OnOpen\n      55 OnClose\n")
        code, _, err = run("follow", path, "OnOpen")
        self.assertEqual(code, 1)
        self.assertIn(f"{UBER} has no bytecode in the export", err)

    def test_export_without_bytecode(self):
        path = os.path.join(self.tmp.name, "nobytecode.json")
        with open(path, "w", encoding="utf-8") as fh:
            json.dump([{"Type": "Function", "Name": "F"}], fh)
        code, _, err = run("list", path)
        self.assertEqual(code, 1)
        self.assertIn("ReadScriptData", err)
        self.assertIn("EGAME", err)


if __name__ == "__main__":
    unittest.main()
