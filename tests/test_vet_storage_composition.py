"""Static checks for ownership through copied and shared storage."""

import unittest
from tests import test_project_memory_verdict as project, test_rust_compiler as native
from verification.practical import (
    memory_campaign as campaign,
    memory_products as models,
)


class StorageComposition(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    check = project.ProjectMemoryVerdictTests.check

    def verify(self, source, select, minimum=1):
        plan = [p for p in source() if not p.checked and select(p.name)]
        self.assertGreaterEqual(len(plan), minimum)
        self.assertEqual({p.fault for p in plan}, {True, False})
        for p, row in zip(plan, campaign.compare.run(plan), strict=True):
            with self.subTest(name=p.name):
                self.assertEqual(campaign.issue(p, row), "", row)
                self.assertEqual(row["result"], "unsafe" if p.fault else "safe", row)

    def test_arena_reuse(self):
        self.verify(models.arenas, lambda n: "-destroy-" in n and "-index-1-" in n, 24)
        self.check(
            """region: mem.Arena
mem.arena_init_growing(&region) or_else panic("first")
mem.arena_init_growing(&region) or_else panic("second")
mem.arena_destroy(&region)""",
            "undetermined",
            declarations='import mem "core:mem/virtual"',
        )

    def test_copied_table_lookup(self):
        self.verify(models.maps, lambda n: "-alias-index-" in n, 64)
        self.check(
            "m:=make(map[int]int); m[1]=9; second:=m; clear(&m); _=second[1]; delete(m)",
            "undetermined",
        )

    def test_value_and_reference_rows(self):
        self.verify(
            models.nested,
            lambda n: "-0-index-" in n and ("-subview-" in n or "-rotate-old-" in n),
            100,
        )

    def test_inline_array_copy_is_independent(self):
        defs = "Row :: struct { items: []int }\nGrid :: struct { rows: [1]Row }"
        for owner, verdict in (("a", "unsafe"), ("b", "safe")):
            self.check(
                "a:=make([]int,1); b:=make([]int,1); box:=Grid{{{a}}}; second:=box; "
                "box.rows[0].items=b; "
                f"delete({owner}); _=second.rows[0].items[0]",
                verdict,
                declarations=defs,
            )

    def test_fresh_results_keep_distinct_backing(self):
        self.verify(models.compositions, lambda n: "-index-local-1-" in n, 64)

    def test_heterogeneous_reader_instances(self):
        self.verify(models.specialties, lambda n: "-right-1-True-" in n, 72)

    def test_projection_needs_a_read(self):
        self.check(
            "a:=make([]int,2); a[0]=4; delete(a); _=read(a)",
            "undetermined",
            declarations="read :: fn(x: []int) -> int { 0 if len(x)==2 else x[0] }",
        )

    def test_borrowed_text_across_table_operations(self):
        self.verify(models.keys, lambda n: "-333-" in n, 72)
        self.check(
            'k:=f"row {8}"; j:=f"row {8}"; a:=set[string]{k,j}; delete(k); _="row 8" in a; delete(a); delete(j)',
            "undetermined",
        )

    def test_loop_summary_matches_only_isolated_cleanup(self):
        self.verify(models.budgets, lambda n: "-65-" in n, 96)
        result = self.check(
            "for i in 0..<9 { tmp:=make([]int,1); if len(tmp)>0 { delete(tmp) }; _=len(tmp) }",
            "undetermined",
        )
        self.assertTrue(
            any("32 executions" in gap["message"] for gap in result["undetermined"]),
            result,
        )
        self.check(
            "a:=make([]int,1); a[0]=11; for i in 0..<9 { tmp:=make([]int,1); if len(tmp)>0 { delete(tmp) } else { delete(a) } }; delete(a)",
            "undetermined",
        )

    def test_buffer_growth_and_copied_headers(self):
        self.verify(models.growth, lambda n: "-1-forward-" in n, 192)

    def test_resized_prefix_and_alias_lifetimes(self):
        for cap, verdict in [(2, "unsafe"), (6, "safe")]:
            data = self.check(
                f"xs:=make([dynamic]int,2,{cap}); xs[0]=4; view:=xs[:]; reserve(&xs,5); "
                "if xs[0]==4 { _=view[0] }; delete(xs)",
                verdict,
            )
            if verdict == "unsafe":
                self.assertTrue(any("relocate" in e["message"] for e in data["trace"]))
        self.check(
            "xs:=make([dynamic]int,2,4); xs[1]=9; saved:=xs[:]; resize(&xs,1); resize(&xs,2); if saved[1]!=0 { delete(xs) }; delete(xs)",
            "safe",
        )
        self.check(
            "xs:=make([dynamic]int,2,4); xs[1]=9; saved:=xs[:]; resize(&xs,1); append(&xs,5); if saved[1]==5 { delete(xs) }; delete(xs)",
            "unsafe",
        )
        self.check(
            "xs:=make([dynamic]int,2,4); xs[0]=1; old:=xs; resize(&xs,4); _=old[2]; delete(xs); delete(xs)",
            "safe",
        )
        self.check(
            "xs:=make([dynamic]int,2,2); xs[0]=4; defer delete(xs); reserve(&xs,5); _=xs[0]",
            "safe",
        )

    def test_only_reachable_converted_reads_supply_a_witness(self):
        defs = "extract :: fn(v: []$T) -> int { int(v[0]) }"
        for typ in ("i8", "i16", "u16", "i32", "u32", "u8", "int"):
            for match in (False, True):
                with self.subTest(typ=typ, match=match):
                    self.check(
                        f"x:=make([]{typ},2); x[1]=3; tail:=x[1:]; tail[0]=5; "
                        f"n:=extract(tail); if n == {5 if match else 3} {{ delete(x) }}; delete(x)",
                        "unsafe" if match else "safe",
                        declarations=defs,
                    )

    def test_opaque_write_clears_a_known_slot(self):
        # A narrow read without a conversion is deliberately opaque.
        # A hypothetical branch alone cannot witness an unsafe path.
        self.check(
            "x:=make([]i32,2); x[0]=3; x[1]=5; "
            "tmp:=x[1]; x[0]=tmp; if extract(x) == 3 { delete(x) }; delete(x)",
            "undetermined",
            declarations="extract :: fn(v: []$T) -> int { int(v[0]) }",
        )
