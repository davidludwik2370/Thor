"""Callback windows alias a fixed location. Only positive controls run natively."""
import unittest

from tests import test_project_memory_verdict as verdict, test_rust_compiler as base
from tests.test_project_callback_tables import LOCAL, NODE, OPS, TRAP


class CallbackWindowTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = verdict.ProjectMemoryVerdictTests.check

    def check_target(self, setup, target, drops, declarations=NODE):
        info = self.check(LOCAL + setup + f"; {target}(n); _=n.value; free(n)",
                          "unsafe" if drops else "safe", declarations=declarations)
        if drops:
            self.assertIn("ended", info["trace"][-1]["message"], info)

    def test_reslicing_copies_and_saved_values(self):
        prefix = """ops := [4]Op{drop,touch,touch,drop}
w := ops[1:3]
alias := w
tail := alias[1:]
saved := alias[-1]
fixed := ops
tail[0] = drop"""
        for target, drops in (("ops[2]", True), ("w[0]", False), ("w[-1]", True),
                              ("alias[1]", True), ("fixed[2]", False), ("saved", False)):
            with self.subTest(target=target):
                self.check_target(prefix, target, drops)

    def test_rebinding_a_header_and_overwriting_a_fixed_location(self):
        setup = """a := [2]Op{touch,touch}
b := [2]Op{drop,touch}
view := a[:]
old := view
view = b[:]
a = b
b[0] = touch
view[1] = drop"""
        for target, drops in (("a[0]", True), ("a[1]", False), ("old[0]", True),
                              ("old[1]", False), ("view[0]", False), ("b[1]", True)):
            with self.subTest(target=target):
                self.check_target(setup, target, drops)

    def test_parallel_stores_use_absolute_locations(self):
        table = "t:=[3]Op{touch,drop,touch}; p:=t[:2]; q:=t[1:]"
        swap = table + "; p[1], q[1] = q[1], p[1]"
        for target, drops in (("t[1]", False), ("q[1]", True), ("p[0]", False)):
            with self.subTest(target=target):
                self.check_target(swap, target, drops)
        for alias in ("q[0]", "t[1]"):
            self.check(table + f"; p[-1], {alias} = touch, drop", "undetermined",
                       declarations=NODE)

    def test_late_lookup_including_shadow_and_callee(self):
        decl = NODE + "\nset :: proc(ops: []Op) { ops[0] = drop }"
        prefix = "t:=[2]Op{touch,touch}; w:[]Op=t[1:]"
        for edit in ("set(w)", "t[1]=drop", "w[0]=drop", "{ t:=w; t[0]=drop }"):
            with self.subTest(edit=edit):
                self.check(LOCAL + prefix + "; { defer w[0](n); " + edit + " }; _=n.value",
                           "unsafe", declarations=decl)
        self.check_target(prefix + "; { t:=[1]Op{drop}; other:=t[:]; other[0]=drop }",
                          "w[0]", False)

    def test_window_lifetime_bounds_and_nil(self):
        prefix = "ops:=[2]Op{touch,nil}; w:=ops[:1]; "
        self.check(LOCAL + prefix + "i:=len(w); w[i](n); free(n); free(n)", "safe",
                   declarations=NODE)
        self.check(LOCAL + prefix + "w=ops[1:]; w[0](n)", "unsafe", declarations=NODE)
        dangling = prefix + "{ nested:=[1]Op{touch}; w=nested[:] }; "
        for access in ("w[0](n)", "w[0]=drop", "for cb in w { cb(n) }"):
            with self.subTest(access=access):
                info = self.check(LOCAL + dangling + access, "unsafe", declarations=NODE)
                self.assertIn("scope ended", info["trace"][-1]["message"])
        self.check(LOCAL + prefix + "w[0](n); free(n)", "undetermined",
                   declarations=NODE, flags=["-no-bounds-check"])

    def test_unknown_index_respects_extent_and_changed_snapshot(self):
        decl = NODE + "\npick :: fn(x:int)->int { x }"
        prefix = LOCAL + "t:=[4]Op{drop,touch,touch,drop}; i:=pick(0); w:=t[1:3]; w[i](n); "
        self.check(prefix + "free(n)", "safe", declarations=decl)
        for edit in ("t[2]=drop; w[i](n)", "w=t[:2]; w[i](n)", "w[i]=drop; t[1](n)"):
            with self.subTest(edit=edit):
                self.check(prefix + edit + "; _=n.value", "undetermined", declarations=decl)

    def test_range_uses_current_slot_and_relative_index(self):
        prefix = "x:=0; t:=[4]Op{sub,add,add,sub}; w:=t[1:3]; "
        for loop in ("for op,i in w { if i==0 { t[2]=sub }; op(&x) }",
                     "#reverse for op,i in w { if i==1 { w[0]=sub }; op(&x) }"):
            for relation, expected in (("!=", "safe"), ("==", "unsafe")):
                with self.subTest(loop=loop, relation=relation):
                    self.check(prefix + loop + f"; if x{relation}1 {{ {TRAP} }}", expected,
                               declarations=OPS)

    def test_native_views_keep_locations_across_copy_and_assignment(self):
        self.source.write_text("package main\n" + OPS + """
main :: proc() {
    t := [3]Op{sub,add,add}
    view := t[1:]
    saved := view[0]
    before := t
    tail := view[1:]
    x := 0
    for op,i in view {
        if i == 0 { tail[0] = sub }
        op(&x)
    }
    if x != 1 { panic("late load") }
    t = [3]Op{add,sub,sub}
    view[0](&x)
    if x != 0 { panic("lost array identity") }
    saved(&x)
    before[2](&x)
    if x != 4 { panic("lost snapshot") }
}
""")
        for flags in ([], ["-disable-assert"], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke("rust", "run", flags)
                self.assertEqual(run.returncode, 0, run.stderr)

    def test_rebound_range_does_not_use_the_original_header_as_evidence(self):
        setup = LOCAL + "a:=[2]Op{touch,touch}; b:=[2]Op{drop,drop}; w:=a[:]; "
        for source in ("b[:]", "a[1:]"):
            report = self.check(setup + "for op,i in w { if i==0 { w=" + source +
                                " }; op(n) }; _=n.value; free(n)", "undetermined", declarations=NODE)
            self.assertTrue(any("changed identity or extent" in event["message"]
                                for event in report["undetermined"]), report)
        # The same change after the final load or before a break is harmless.
        for change in ("if i==1 { w=b[:] }", "if i==0 { w=b[:]; break }"):
            self.check(setup + "for op,i in w { " + change + "; op(n) }; free(n)",
                       "safe", declarations=NODE)

    def test_native_rebinding_observes_new_slots_with_original_trip_count(self):
        self.source.write_text("package main\n" + OPS + """
main :: proc() {
    a := [2]Op{add,add}
    b := [3]Op{sub,sub,sub}
    ops := a[:]
    x := 0
    count := 0
    for op, i in ops {
        count += 1
        if i == 0 { ops = b[:] }
        op(&x)
    }
    if count != 2 || x != 1 { panic("unexpected range lowering") }
}
""")
        for flags in ([], ["-disable-assert"], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke("rust", "run", flags)
                self.assertEqual(run.returncode, 0, run.stderr)

    def test_callback_storage_ownership_and_stopping_sources(self):
        self.check("ops:=[2]Op{touch,drop}; v:=ops[1:]; delete(v)", "unsafe", declarations=NODE)
        self.check("ops:=[2]Op{touch,drop}; v:=ops[1:]; delete(v[:0])", "undetermined",
                   declarations=NODE)
        self.check("ops:=[2]Op{touch,drop}; v:=ops[1:]; if len(v[:0])!=0 { delete(v) }",
                   "safe", declarations=NODE)
        setup = "a:=[2]Op{touch,touch}; v:=a[:]; { b:=a; v=b[:] }; i:=2; "
        for assign in ("a[i]=v[0]", "v[0]=a[i]"):
            self.check(setup + assign, "undetermined", declarations=NODE)
