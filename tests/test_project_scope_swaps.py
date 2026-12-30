"""Lifetime and binding identity across nested scopes and simultaneous stores."""

import unittest

from tests import test_project_memory_verdict as project, test_rust_compiler as base
from tests.test_project_callback_tables import NODE, OPS


class ScopeAndAssignmentTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = project.ProjectMemoryVerdictTests.check

    def check_read(self, body, bad, site, *, declarations=""):
        report = self.check(body, "unsafe" if bad else "safe", declarations=declarations)
        if bad:
            pos = report["trace"][-1]["pos"]
            source = self.source.read_bytes()
            self.assertEqual(source[pos["offset"] : pos["end_offset"]], site.encode())

    def test_shadowed_header_restores_outer_only(self):
        for decl in ("x := b", "x: []int = b"):
            for read in ("x", "saved"):
                for dropped in ("a", "b"):
                    with self.subTest(decl=decl, read=read, dropped=dropped):
                        self.check_read(
                            f"""a := make([]int, 2)
b := make([]int, 2)
x := a
saved := x
{{
    {decl}
    saved = x
    {{ x := a[1:]; _ = x[0] }}
}}
delete({dropped})
_ = {read}[0]
delete({"b" if dropped == "a" else "a"})""",
                            (read == "x") == (dropped == "a"),
                            read + "[0]",
                        )

    def test_immutable_shadow_selects_its_own_view(self):
        for dropped in ("a", "b"):
            self.check_read(
                f"""a := make([]int, 1)
b := make([]int, 1)
x := a
{{
    x :> b
    delete({dropped})
    _ = x[0]
}}
delete({"b" if dropped == "a" else "a"})""",
                dropped == "b",
                "x[0]",
            )

    def test_shadowed_initializer_uses_outer_and_keeps_offset(self):
        for index in (0, 1):
            self.check_read(
                f"""a := make([]int, 3)
b := make([]int, 1)
a[{index}] = 7
x := a
{{
    x := x[1:]
    if x[0] == 7 {{ delete(b) }}
}}
_ = b[0]
delete(a)""",
                index == 1,
                "b[0]",
            )

    def test_deferred_binding_visibility_and_assignment(self):
        for early in (True, False):
            for dropped in ("a", "b"):
                with self.subTest(early=early, dropped=dropped):
                    read = "defer { _ = x[0] }"
                    self.check_read(
                        f"""a := make([]int, 2)
b := make([]int, 2)
x := a
{{
    {read if early else ""}
    x := b
    {"" if early else read}
    delete({dropped})
}}
delete({"b" if dropped == "a" else "a"})""",
                        early == (dropped == "a"),
                        "x[0]",
                    )
        self.check_read(
            """a := make([]int, 1)
b := make([]int, 1)
x := a
{
    defer { x = b }
    x := a
    defer { _ = x[0] }
}
delete(b)
_ = x[0]""",
            True,
            "x[0]",
        )

    def test_cleanup_registered_on_both_sides_of_shadow(self):
        for decl in ("x := make([]int, 1); defer delete(x)", "x ~:= make([]int, 1)"):
            self.check(
                f"""a := make([]int, 1)
x := a
{{
    defer delete(x)
    {decl}
    defer {{ _ = x[0] }}
}}""",
                "safe",
            )

    def test_hidden_backing_lives_through_all_scope_actions(self):
        prefix = """x := [2]int{1, 2}
saved := x[:]
{
    defer { _ = saved[0] }
    x := [2]int{3, 4}
    saved = x[:]
}
_ = x[0]"""
        self.check(prefix, "safe")
        self.check_read(prefix + "\n_ = saved[0]", True, "saved[0]")

    def test_break_continue_and_return_restore_names(self):
        for branch in ("break", "continue"):
            self.check_read(
                f"""a := make([]int, 1)
b := make([]int, 1)
x := a
for i in 0..<2 {{
    x := b
    defer {{ _ = x[0] }}
    {branch}
}}
delete(a)
_ = x[0]""",
                True,
                "x[0]",
            )
        self.check_read(
            "f()",
            True,
            "x[0]",
            declarations="""f :: proc() {
    x := make([]int, 1)
    defer { _ = x[0] }
    delete(x)
    {
        x := make([]int, 1)
        defer delete(x)
        return
    }
}""",
        )

    def test_native_deferred_lexical_scope(self):
        self.source.write_text("""package main
main :: proc() {
    a := [2]int{2, 3}
    b := [2]int{5, 7}
    x := a[:]
    n := 0
    {
        defer { n = 10*n + x[0] }
        x := b[:]
        defer { n = 10*n + x[0] }
        x = x[1:]
    }
    if n != 72 || x[0] != 2 { panic("wrong binding at unwind") }
}
""")
        self.run_positive()

    def run_positive(self):
        for flags in ([], ["-disable-assert"], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke("rust", "run", flags)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual(result.stdout, "")

    def test_three_way_view_rotation_across_storage_kinds(self):
        for assignment, owners in (
            ("x, h.item, rows[0] = h.item, rows[0], x", "bca"),
            ("rows[0], x, h.item = h.item, rows[0], rows[0]", "ccb"),
        ):
            for operand, owner in zip(("x", "h.item", "rows[0]"), owners, strict=True):
                for dropped in "abc":
                    with self.subTest(assignment=assignment, operand=operand, dropped=dropped):
                        self.check_read(
                            f"""a := make([]int, 2)
b := make([]int, 2)
c := make([]int, 2)
x := a[1:]
h := Holder{{b[1:]}}
rows := [1][]int{{c[1:]}}
{assignment}
delete({dropped})
_ = {operand}[0]""",
                            owner == dropped,
                            operand + "[0]",
                            declarations="Holder :: struct { item: []int }",
                        )

    def test_simultaneous_rows_preserve_offsets_and_snapshots(self):
        for access, expected in (("rows[0]", 8), ("rows[1]", 4), ("copy[0]", 4), ("v[0]", 4)):
            for value in (4, 8):
                with self.subTest(access=access, value=value):
                    self.check_read(
                        f"""a := make([]int, 3)
b := make([]int, 1)
a[1] = 4
a[2] = 8
rows := [2][]int{{a[1:], a[2:]}}
copy := rows
v := rows[1:]
i := 0
v[i], rows[i] = rows[i], rows[-1]
delete(b)
if {access}[0] == {value} {{ _ = b[0] }}
delete(a)""",
                        expected == value,
                        "b[0]",
                    )

    def test_parallel_targets_must_be_distinct_and_stable(self):
        setup = """a := make([]int, 1)
b := make([]int, 1)
rows := [2][]int{a, b}
v := rows[1:]
"""
        for destination in ("rows[-1]", "v[0]", "rows[compute()]"):
            self.check(
                setup + f"rows[1], {destination} = a, b\ndelete(a)\n_ = rows[1][0]",
                "undetermined",
                declarations="compute :: proc() -> int { return 0 }",
            )

    def test_shadowed_and_deferred_view_swap(self):
        for read, owner in (("x", "a"), ("y", "c")):
            for dropped in "abc":
                self.check_read(
                    f"""a := make([]int, 1)
b := make([]int, 1)
c := make([]int, 1)
x := a
y := b
{{
    x := c
    defer x, y = y, x
}}
delete({dropped})
_ = {read}[0]""",
                    owner == dropped,
                    read + "[0]",
                )

    def test_native_view_rotation(self):
        self.source.write_text("""package main
Holder :: struct { item: []int }
main :: proc() {
    a := make([]int, 4)
    defer delete(a)
    a[1] = 2
    a[2] = 3
    a[3] = 4
    x := a[1:]
    h := Holder{a[2:]}
    rows := [2][]int{x, a[3:]}
    v := rows[1:]
    copy := rows
    x, h.item, v[0] = h.item, rows[-1], x
    if x[0] != 3 || h.item[0] != 4 || rows[1][0] != 2 || copy[1][0] != 4 {
        panic("view rotation")
    }
}
""")
        self.run_positive()

    def test_callback_copies_have_independent_destinations(self):
        setup = """n := new(Node) or_panic
t := [2]Op{touch, drop}
copy := t
saved := t[0]
t[0], copy[0], t[1], copy[1] = t[1], t[0], copy[0], copy[1]
"""
        for operand, bad in (
            ("t[0]", True),
            ("copy[0]", False),
            ("t[1]", False),
            ("copy[1]", True),
            ("saved", False),
        ):
            with self.subTest(operand=operand):
                self.check_read(
                    setup + f"apply({operand}, n)\n_ = n.value\nfree(n)",
                    bad,
                    "n.value",
                    declarations=NODE,
                )

    def test_swap_in_defer_preserves_late_table_read(self):
        for operand, bad in (("t[0]", True), ("old", False), ("t[-1]", False)):
            self.check_read(
                f"""n := new(Node) or_panic
t := [2]Op{{touch,drop}}
old := t[0]
i := 0
{{
    defer {operand}(n)
    defer t[i], t[-1] = t[-1], t[i]
}}
_ = n.value
free(n)""",
                bad,
                "n.value",
                declarations=NODE,
            )

    def test_callback_rotation_with_named_targets(self):
        setup = """n := new(Node) or_panic
t := [2]Op{touch, drop}
cb := touch
cb, t[1], t[0] = t[1], cb, drop
"""
        for operand, bad in (("t[0]", True), ("cb", True), ("t[1]", False)):
            self.check_read(
                setup + f"{operand}(n)\n_ = n.value\nfree(n)", bad, "n.value", declarations=NODE
            )

    def test_indeterminate_targets_and_conflicting_slots_stay_unproved(self):
        decl = NODE + "\nmutable: Op = touch\npick :: fn(x:int) -> int { x }"
        setup = "n := new(Node) or_panic\nt := [2]Op{touch, mutable}\n"
        report = self.check(
            setup + "t[0], t[1] = t[1], t[0]\nt[0](n)\nfree(n)", "undetermined", declarations=decl
        )
        self.assertTrue(
            any(
                "callback" in r["message"] and "mutable" in r["message"]
                for r in report["undetermined"]
            ),
            report,
        )
        # A mutable package variable has its own startup obligation. Use a
        # known target with an unproved body to isolate target selection.
        decl = NODE + "\nopaque :: proc(n:^Node) { _ = rawptr(n) }\npick :: fn(x:int) -> int { x }"
        setup = setup.replace("mutable", "opaque")
        for slot, expected in ((0, "undetermined"), (1, "safe")):
            self.check(
                setup + f"t[0], t[1] = t[1], t[0]\nt[{slot}](n)\nfree(n)",
                expected,
                declarations=decl,
            )
        for slot in ("t[-1]", "t[pick(0)]"):
            self.check(
                setup + f"t[1], {slot} = touch, drop\nt[1](n)\nfree(n)",
                "undetermined",
                declarations=decl,
            )

    def test_parallel_rhs_projects_from_the_original_binding(self):
        for slot, owner in (("x", "b"), ("y", "a")):
            self.check_read(
                f"""a := make([]int, 3)
b := make([]int, 3)
x := a
y := b
x, y = y[1:], x[1:]
delete(a)
_ = {slot}[0]
delete(b)""",
                owner == "a",
                slot + "[0]",
            )

    def test_bounds_trap_does_not_hide_computed_sibling(self):
        for values in ("x[2:], choose(y)", "choose(y), x[2:]"):
            self.check(
                f"""x := make([]int, 1)
y := make([]int, 1)
x, y = {values}""",
                "undetermined",
                declarations="choose :: proc(a: []int) -> []int { return a }",
            )

    def test_native_callback_copies_and_deferred_swap(self):
        self.source.write_text(
            "package main\n"
            + OPS
            + """
main :: proc() {
    n := 10
    t := [2]Op{add,sub}
    copy := t
    old := t[0]
    {
        defer t[0](&n)
        defer t[0], t[-1] = t[-1], t[0]
    }
    if n != 9 { panic("deferred swap") }
    copy[0](&n)
    old(&n)
    if n != 13 { panic("callback copies") }
    t[0], copy[0], t[1] = copy[0], t[0], sub
    t[0](&n)
    if n != 15 { panic("first slot") }
    copy[0](&n)
    t[1](&n)
    if n != 13 { panic("other slots") }
}
"""
        )
        self.run_positive()
