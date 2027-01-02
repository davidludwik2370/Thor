"""Scope-exit decisions. Only the native positive control is executed."""

import unittest

from tests import test_project_memory_verdict as project, test_rust_compiler as base


class DeferredReadTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = project.ProjectMemoryVerdictTests.check

    def test_cleanup_stack_and_witness_location(self):
        for cleanup in ("defer delete(a)", "defer { delete(a) }"):
            for read in ("defer { _ = a[0] }", "defer { defer { _ = a[0] } }"):
                with self.subTest(cleanup=cleanup, read=read):
                    self.check(f"a := make([]int, 1)\n{cleanup}\n{read}", "safe")
                    info = self.check(f"a := make([]int, 1)\n{read}\n{cleanup}", "unsafe")
                    trace = info["trace"]
                    self.assertEqual(trace[-1]["pos"]["line"], 5)
                    self.assertIn("after its release", trace[-1]["message"])
                    self.assertTrue(any("deferred statement" in t["message"] for t in trace))
        self.check("a ~:= make([]int, 1)\ndefer { _ = a[0] }", "safe")

    def test_exit_uses_current_values_in_reverse_order(self):
        prefix = """a := make([]int, 1)
b := make([]int, 1)
v := a
defer delete(a)
"""
        for bind in ("defer { v = b }", "defer v = b"):
            with self.subTest(bind=bind):
                self.check(prefix + bind + "\ndefer { _ = v[0] }\ndelete(b)", "safe")
                self.check(prefix + "defer { _ = v[0] }\n" + bind + "\ndelete(b)", "unsafe")
        for flag, expected in (("true", "unsafe"), ("false", "safe")):
            self.check(
                "a := make([]int, 1)\nuse := false\ndefer { if use { _ = a[0] } }\n"
                f"use = {flag}\ndelete(a)",
                expected,
            )

    def test_bindings_do_not_follow_later_shadowing(self):
        info = self.check(
            "a := make([]int, 1)\ndefer { if n == 0 { _ = a[0] } }\nn := 1\ndelete(a)",
            "undetermined",
            declarations="n :: 0",
        )
        # The independent structural proof may report its own stop first.
        self.assertTrue(
            any(
                "later binding" in reason["message"]
                and reason["pos"]["line"] == 5
                and reason["pos"]["column"] == 12
                for reason in info["undetermined"]
            ),
            info,
        )

    def test_deferred_control_selects_at_exit(self):
        for stmt in (
            "if take { _ = a[0] }",
            "switch take { case true: _ = a[0] }",
            "for i in 0..<2 { if take { _ = a[i] } }",
        ):
            for initial, final, verdict in (("false", "true", "unsafe"), ("true", "false", "safe")):
                with self.subTest(stmt=stmt, final=final):
                    self.check(
                        f"""a := make([]int, 2)
take := {initial}
defer {stmt}
take = {final}
delete(a)""",
                        verdict,
                    )
        for binding in ("v", "&v"):
            for released, verdict in (("a", "safe"), ("b", "unsafe")):
                with self.subTest(binding=binding, released=released):
                    self.check(
                        f"""a := make([]int, 2)
b := make([]int, 2)
rows := [1][]int{{a}}
{{
    defer for {binding} in rows {{ _ = v[0] }}
    rows[0] = b[1:]
    delete({released})
}}
delete({"b" if released == "a" else "a"})""",
                        verdict,
                    )

    def test_branch_unwinds_only_the_scopes_it_leaves(self):
        for op in ("break", "continue"):
            for loop in ("i in 0..<2", "_, i in ticks"):
                prefix = "ticks := [2]int{}\n" if "ticks" in loop else ""
                with self.subTest(op=op, loop=loop):
                    # The inner defer runs before the iteration's outer read.
                    info = self.check(
                        prefix
                        + f"""a := make([]int, 2)
for {loop} {{
    defer {{ _ = a[i] }}
    if i == 1 {{
        defer delete(a)
        {op}
    }}
}}""",
                        "unsafe",
                    )
                    line = info["trace"][-1]["pos"]["line"]
                    self.assertIn("a[i]", self.source.read_text().splitlines()[line - 1])
                    # Cleanup at procedure exit must not run at the branch.
                    self.check(
                        prefix
                        + f"""a := make([]int, 2)
defer delete(a)
for {loop} {{
    defer {{ _ = a[i] }}
    if i == 0 {{ {op} }}
}}
_ = a[0]""",
                        "safe",
                    )
        for op, expected in (("break", "unsafe"), ("continue", "safe")):
            with self.subTest(switch_exit=op):
                self.check(
                    f"""a := make([]int, 1)
for i in 0..<1 {{
    defer {{ _ = a[0] }}
    switch i {{ case 0: {op} }}
    delete(a)
}}""",
                    expected,
                )

    def test_break_skips_next_iteration_and_continue_reaches_it(self):
        for op, expected in (("break", "safe"), ("continue", "unsafe")):
            self.check(
                f"""a := make([]int, 1)
for i in 0..<2 {{
    if i == 0 {{ delete(a); {op} }}
    defer {{ _ = a[0] }}
}}""",
                expected,
            )

    def test_labeled_exit_needs_its_own_target_proof(self):
        self.check(
            """a := make([]int, 1)
outer: for i in 0..<2 {
    defer { _ = a[0] }
    for j in 0..<2 { if i == j { break outer } }
}
delete(a)""",
            "undetermined",
        )

    def test_early_return_and_iteration_lifetime(self):
        for stale in (False, True):
            with self.subTest(stale=stale):
                retire = "delete(a)" if stale else ""
                cleanup = "" if stale else "delete(a)"
                expected = "unsafe" if stale else "safe"
                self.check(
                    "a := make([]int, 2)\n_ = f(a)\n" + cleanup,
                    expected,
                    declarations="""f :: proc(a: []int) -> int {
    if len(a) == 2 {
        defer { _ = a[0] }
        %s
        return 3
    }
    return 4
}"""
                    % retire,
                )
                self.check(
                    """a := make([]int, 2)
for i in 0..<2 {
    defer { _ = a[i] }
    if i == 1 { %s }
}
%s"""
                    % (retire, cleanup),
                    expected,
                )

    def test_return_snapshots_header_but_does_not_keep_storage_alive(self):
        for ret in ("return a", "out = a\n    return"):
            for free in ("", "delete(out)"):
                with self.subTest(ret=ret, free=free):
                    report = self.check(
                        "s := pick()\n_ = s[0]\ndelete(s)",
                        "unsafe" if free else "safe",
                        declarations="""pick :: proc() -> (out: []int) {
    a := make([]int, 1)
    b := make([]int, 1)
    defer {
        %s
        out = b
        delete(b)
    }
    %s
}"""
                        % (free, ret),
                    )
                    if free:
                        line = report["trace"][-1]["pos"]["line"]
                        self.assertEqual(self.source.read_text().splitlines()[line - 1], "_ = s[0]")

    def test_native_return_order_and_late_read(self):
        # Observe both the value visible to the defer and the returned value.
        # Use explicit failures so the unchecked build exercises every read.
        self.source.write_text("""package main
pick :: proc(a, b, observed: []int, bare: bool) -> (out: []int) {
    defer { observed[0] = out[0]; out = b }
    if bare { out = a; return }
    return a
}
main :: proc() {
    a := make([]int, 2)
    defer delete(a)
    b := make([]int, 2)
    defer delete(b)
    seen := make([]int, 1)
    defer delete(seen)
    a[0] = 3
    b[0] = 8
    b[1] = 11
    r := pick(a, b, seen, false)
    if seen[0] != 3 || r[0] != 3 { panic("explicit return") }
    seen[0] = 0
    s := pick(a, b, seen, true)
    if seen[0] != 3 || s[0] != 3 { panic("bare return") }
    {
        rows := [1][]int{a}
        defer { seen[0] = rows[0][0] }
        defer { rows[0] = b[1:] }
    }
    if seen[0] != 11 { panic("deferred read") }
    visits := 0
    for i in 0..<3 {
        defer { visits = 10*visits + i + 1 }
        if i == 0 { continue }
        if i == 1 { break }
    }
    if visits != 12 { panic("iteration unwind") }
    {
        take := false
        defer if take { visits = 10*visits + 1 }
        defer switch take { case true: visits = 10*visits + 2 }
        defer for x in b { visits = 100*visits + x }
        take = true
    }
    if visits != 12081121 { panic("late control operands") }
}
""")
        for flags in ([], ["-disable-assert"], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke("rust", "run", flags)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                self.assertEqual(run.stdout, "")

    def test_fixed_array_copy_has_independent_slots_and_shared_views(self):
        for init in (
            "rows := [1][]int{a[1:]}",
            "rows: [1][]int = {a[1:]}",
            "rows := [?][]int{a[1:]}",
        ):
            for update in ("rows[0] = b[1:]", "other := [1][]int{b}\nrows = other"):
                for which, expected in (("snapshot", "safe"), ("rows", "unsafe")):
                    with self.subTest(init=init, update=update, read=which):
                        self.check(
                            f"""a := make([]int, 2)
b := make([]int, 2)
{init}
snapshot := rows
defer delete(a)
defer {{ _ = {which}[0][0] }}
{update}
delete(b)""",
                            expected,
                        )
        self.check(
            """a := make([]int, 2)
rows := [1][]int{a[1:]}
saved := rows
defer { _ = saved[0][0] }
delete(a)""",
            "unsafe",
        )

    def test_reassigned_callback_and_named_forwarding(self):
        declarations = """first :: fn(v: []int) -> int { v[0] }
second :: fn(v: []int) -> int { return v[1] }
call :: fn(v: []$T, read: fn([]T) -> int) -> int { read(v) }"""
        for read in ("cb(a)", "call(a, cb)", "call(read=cb, v=a)", "call(v=a, read=cb)"):
            for selected, expected in (("first", "safe"), ("second", "unsafe")):
                with self.subTest(read=read, selected=selected):
                    self.check(
                        """a := make([]int, 2)
defer delete(a)
a[1] = 8
b := make([]int, 1)
cb := first
{
    defer {
        n := %s
        if n == 8 { _ = b[0] }
    }
    cb = %s
    delete(b)
}"""
                        % (read, selected),
                        expected,
                        declarations=declarations,
                    )

    def test_stale_argument_requires_an_actual_in_bounds_read(self):
        for expr in ("len(v)", "1 if true else v[0]", "v[2]"):
            with self.subTest(expr=expr):
                report = self.check(
                    "a := make([]int, 1)\ndefer { _ = f(a) }\ndelete(a)",
                    "undetermined",
                    declarations=f"f :: fn(v: []int) -> int {{ {expr} }}",
                )
                self.check_entry_reason(report, "f(a)", "a")
                self.assertEqual(any("trap before the read" in e["message"]
                                     for e in report["undetermined"]), expr == "v[2]", report)

    def check_entry_reason(self, report, call, argument):
        source = self.source.read_bytes()
        start = source.index(call.encode()) + call.index(argument, call.index("("))
        reasons = [
            reason
            for reason in report["undetermined"]
            if "aliases released storage at call entry" in reason["message"]
        ]
        self.assertEqual(len(reasons), 1, report)
        pos = reasons[0]["pos"]
        self.assertEqual((pos["offset"], pos["end_offset"]), (start, start + len(argument)))

    def test_bounds_trap_preserves_forwarded_argument_location(self):
        declarations = """last :: fn(v: []int) -> int { v[2] }
call :: fn(v: []$T, read: fn([]T) -> int) -> int { read(v) }"""
        for call in ("call(xs, last)", "call(v=xs, read=last)", "call(read=last, v=xs)"):
            with self.subTest(call=call):
                report = self.check(
                    f"xs := make([]int, 1)\ndefer {{ _ = {call} }}\ndelete(xs)",
                    "undetermined",
                    declarations=declarations,
                )
                self.check_entry_reason(report, call, "xs")
                self.assertTrue(any("trap before the read" in reason["message"]
                                    for reason in report["undetermined"]), report)
