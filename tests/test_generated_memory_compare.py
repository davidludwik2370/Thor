"""Compare the checker and project verdicts with small concrete ownership histories."""

from collections import Counter
from itertools import product
from pathlib import Path
import unittest

from tests import test_rust_compiler as native
from verification.practical import memory_cases as cases, memory_compare as compare


class ConcreteModelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.examples = {p.name: p for p in cases.cases()}

    def test_complete_product_and_entry_domains(self):
        plan = list(cases.cases())
        self.assertEqual(len(self.examples), 2496)
        self.assertEqual(len(plan), len({p.source for p in plan}))
        self.assertEqual(plan, list(self.examples.values()))
        self.assertEqual(
            Counter((p.checked, p.fault) for p in plan),
            {(True, False): 240, (True, True): 264, (False, False): 1116, (False, True): 876},
        )
        self.assertEqual(
            Counter(x.fault for p in plan for x in p.paths), {"": 1740, "read": 1206, "release": 54}
        )
        for p in plan:
            self.assertTrue(all(not x.outstanding for x in p.paths), p.name)
            if p.checked:
                peers = tuple(
                    self.examples[p.name[:-2] + "vet-" + a].paths[0] for a in ("true", "false")
                )
                self.assertEqual(p.paths, peers, p.name)
            if p.fault:
                self.assertGreater(compare.fault_line(p), 0)

    def test_two_distinct_allocations_behind_the_same_name(self):
        mem = cases.initial()
        mem.bind("copy", "x", 1)
        mem.read("copy")
        self.assertEqual(mem.value, 12)
        mem.delete("a")
        mem.allocate("a", [4, 5, 6])
        mem.read("a")
        self.assertEqual(mem.value, 4)
        mem.read("copy")
        self.assertEqual(mem.result().fault, "read")
        mem = cases.initial()
        mem.delete("x")
        self.assertEqual(mem.fault, "release")

    def test_saved_vs_late_binding_and_callback_selection(self):
        def paths(name):
            return tuple(x.fault or x.value for x in self.examples[name].paths)

        self.assertEqual(paths("route-field-forward-swap-a-now-fn"), (21, 11))
        self.assertEqual(paths("route-row-index-swap-b-now-fn"), ("read", "read"))
        self.assertEqual(paths("renew-slot-fn-prior-a-fn"), ("read", 21))
        self.assertEqual(paths("renew-slot-fn-replace-a-fn"), (31, 31))
        self.assertEqual(paths("defer-row-index-after-a-saved-fn"), ("read", "read"))
        self.assertEqual(paths("defer-row-index-after-a-x-fn"), (21, "read"))
        self.assertEqual(paths("handoff-generic-tail-same-b-defer-fn"), (11, 21))
        self.assertEqual(paths("callbacks-drop-touch-retire-table-defer-read"), (3,))
        self.assertEqual(paths("callbacks-drop-touch-retire-copy-defer-read"), ("read",))
        self.assertEqual(paths("callbacks-drop-touch-retire-saved-defer-free"), ("release",))
        self.assertEqual(paths("callbacks-drop-touch-retire-table-direct-free"), ("release",))

    def test_execution_rejects_any_faulty_or_non_fn_batch(self):
        good = self.examples["renew-slot-fn-replace-a-fn"]
        source = cases.positive_batch([good], staged=True)
        self.assertEqual(source.count("#run "), 2)
        self.assertEqual(source.count("!= 31"), 2)
        self.assertNotIn("assert(", source)
        for name in ("renew-slot-fn-prior-a-fn", "renew-slot-fn-replace-a-vet-true"):
            with self.assertRaises(ValueError):
                cases.positive_batch([good, self.examples[name]])

    def test_native_deferred_control_only_executes_the_selected_valid_entry(self):
        good = self.examples["defer-row-index-after-a-x-vet-true"]
        source = cases.positive_batch([good], deferred_procs=True)
        self.assertIn("sample_0(true) != 21", source)
        self.assertNotIn("sample_0(false)", source)
        with self.assertRaises(ValueError):
            cases.positive_batch([good], staged=True, deferred_procs=True)
        for name in (
            "defer-row-index-after-a-x-vet-false",
            "defer-row-index-after-a-x-fn",
            "predicate-both-index-if-direct-b-true-false",
        ):
            with self.assertRaises(ValueError):
                cases.positive_batch([self.examples[name]], deferred_procs=True)

    def test_false_safe_wrong_exit_and_impossible_trace_are_detected(self):
        bad = self.examples["predicate-both-index-if-direct-b-true-true"]
        good = self.examples["predicate-both-index-if-direct-b-true-false"]
        line = compare.fault_line(bad)

        def classify(p, verdict, status=0, at=None, reasons=()):
            trace = [] if at is None else [{"pos": {"line": at}}]
            info = dict(verdict=verdict, trace=trace, undetermined=list(reasons))
            row = compare.evaluate(p, status, dict(memory_safety=info))
            return row["result"], compare.disagreement(p, row)

        self.assertEqual(classify(bad, "safe"), ("safe", "false safe"))
        self.assertEqual(classify(good, "unsafe", 3, line), ("unsafe", "false unsafe"))
        self.assertEqual(classify(bad, "unsafe", 3, line - 1), ("unsafe", "wrong witness"))
        self.assertEqual(classify(bad, "unsafe", 3, line), ("unsafe", ""))
        self.assertEqual(classify(bad, "unsafe", 3)[0], "failed")
        self.assertEqual(classify(bad, "unsafe", 0, line)[0], "failed")
        self.assertEqual(classify(bad, "undetermined")[0], "failed")
        self.assertEqual(
            classify(bad, "undetermined", reasons=[{"message": "limit"}]), ("undetermined", "")
        )
        self.assertEqual(classify(good, "safe", 0, line)[0], "failed")

    def test_unrelated_errors_cannot_satisfy_fn_refusal(self):
        bad = self.examples["defer-field-forward-after-a-x-fn"]
        good = self.examples["defer-field-forward-before-a-x-fn"]
        line = compare.fault_line(bad)

        def error(p, code="thor/fn-safety", at=line, file="main.thor"):
            detail = dict(
                type="error",
                code=code,
                msgs=["fn safety: storage was released"],
                pos={"line": at, "file": file},
            )
            row = compare.evaluate(p, 1, dict(errors=[detail]), Path("main.thor").resolve())
            return compare.disagreement(p, row)

        self.assertEqual(error(bad), "")
        self.assertEqual(error(bad, "parse"), "wrong fn diagnostic")
        self.assertEqual(error(bad, at=line + 1), "wrong fn diagnostic")
        self.assertEqual(error(bad, file="other.thor"), "missing fn rejection")
        self.assertEqual(error(good), "valid fn rejected")
        self.assertEqual(
            compare.disagreement(bad, compare.evaluate(bad, 0, {})), "missing fn rejection"
        )
        safe = dict(memory_safety=dict(verdict="safe", trace=[], undetermined=[]))
        claimed = compare.evaluate(bad, 0, safe, through_vet=True)
        self.assertEqual(compare.disagreement(bad, claimed), "false safe")

    def test_wholesale_abstention_does_not_pass(self):
        counts = Counter()
        counts["proc-vet", "predicate", "invalid", "undetermined"] = 384
        missing = list(compare.precision_losses(counts))
        self.assertEqual(len(missing), 12)
        counts["proc-vet", "predicate", "invalid", "unsafe"] = 384
        self.assertEqual(len(list(compare.precision_losses(counts))), 11)
        counts["proc-vet", "defer", "invalid", "unsafe"] = 95
        self.assertIn(
            "defer unsafe fell to 95 (previously 96)", list(compare.precision_losses(counts))
        )

    def test_one_lost_answer_in_any_reviewed_family_fails(self):
        counts = Counter(
            (
                "proc-vet",
                p.family,
                "invalid" if p.fault else "valid",
                "unsafe" if p.fault else "safe",
            )
            for p in self.examples.values()
            if not p.checked
        )
        self.assertEqual(list(compare.precision_losses(counts)), [])
        for key in counts:
            with self.subTest(key=key):
                changed = counts.copy()
                changed[key] -= 1
                changed[(*key[:-1], "undetermined")] += 1
                self.assertEqual(len(list(compare.precision_losses(changed))), 1)


GUARD = """package main
sample :: fn(flag: bool) -> int {
    a := make([]int, 2)
    b := make([]int, 2)
    defer delete(b)
    x := a
    if flag { x = b }
    delete(a)
    n := 7
    if flag { n = x[0] }
    return n
}
main :: proc() { _ = sample(false) }
"""


class GeneratedCompilerTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def test_vet_cannot_launder_a_refused_fn(self):
        plan = [
            p for p in cases.routes() if p.checked and p.name.startswith("route-row-forward-swap-")
        ]
        seen = Counter()
        for p, row in zip(plan, compare.run(plan, through_vet=True), strict=True):
            with self.subTest(case=p.name):
                self.assertEqual(compare.disagreement(p, row), "", row)
                seen[row["result"]] += 1
        self.assertEqual(seen, {"safe": 4, "refused": 2})

    def test_direct_or_negated_formal_only(self):
        # In all invalid variants the false argument leaves x bound to a,
        # and the second decision actually takes the read.
        guarded = {
            "direct": GUARD,
            "negated": GUARD.replace("if flag { n", "if !flag { n = 1 } else { n"),
            "inverse": GUARD.replace("if flag { n", "if !flag { n"),
            "other": GUARD.replace("flag: bool", "flag, other: bool")
            .replace("sample(false)", "sample(false, true)")
            .replace("if flag { n", "if other { n"),
            "mutable": GUARD.replace("flag: bool", "arg: bool")
            .replace("x := a", "flag := arg\n    x := a")
            .replace("n := 7", "n := 7\n    flag = !flag"),
            "assigned": GUARD.replace("n := 7", "n := 7\n    flag = !flag"),
            "shadow": GUARD.replace("n := 7", "n := 7\n    {\n    flag := true").replace(
                "return n", "}\n    return n"
            ),
        }
        plan = [cases.Program("control", name, src, (), True) for name, src in guarded.items()]
        for p, row in zip(plan, compare.run(plan), strict=True):
            with self.subTest(case=p.name):
                if p.name in ("direct", "negated"):
                    self.assertEqual(row["result"], "accepted")
                else:
                    self.assertEqual(row["result"], "refused")
                    code, line, msg = row["errors"][0]
                    self.assertEqual(code, "thor/fn-safety")
                    self.assertIn("x[0]", p.source.splitlines()[line - 1])
                    self.assertIn("released", msg)

    def test_paired_results_and_concrete_callers(self):
        # The complete product is an independent campaign. Keep a cross
        # section in the ordinary suite and require definite project answers
        # in every family for which we already have such a proof.
        plan = []
        for p in cases.cases():
            if p.checked:
                if p.name.startswith(
                    (
                        "route-slot-index-copy-",
                        "route-field-generic-swap-",
                        "route-row-forward-copy-",
                        "handoff-fn-tail-",
                        "renew-slot-fn-",
                        "defer-row-forward-",
                    )
                ):
                    plan.append(p)
            elif p.name.startswith(
                (
                    "route-slot-index-copy-",
                    "route-slot-index-swap-",
                    "route-field-generic-swap-",
                    "route-row-forward-swap-",
                    "handoff-fn-tail-same-b-defer-",
                    "renew-slot-fn-prior-",
                    "predicate-left-index-switch-defer-",
                    "predicate-equal-fn-loop-defer-",
                    "predicate-left-index-block-direct-",
                    "predicate-either-fn-block-defer-",
                    "defer-row-forward-after-",
                    "defer-field-generic-inside-",
                    "defer-slot-index-before-",
                    "callbacks-drop-touch-retire-table-defer-",
                    "callbacks-drop-touch-clear-saved-apply-",
                    "callbacks-drop-touch-clear-table-direct-",
                    "callbacks-drop-touch-swap-table-",
                    "callbacks-touch-drop-swap-copy-",
                    "callbacks-drop-touch-swap-saved-",
                )
            ):
                plan.append(p)
        seen = set()
        for p, row in zip(plan, compare.run(plan), strict=True):
            with self.subTest(case=p.name):
                self.assertEqual(compare.disagreement(p, row), "", row)
                self.assertNotEqual(row["result"], "undetermined")
                seen.add((p.family, p.fault))
        self.assertEqual(
            seen,
            set(
                product(
                    ("route", "handoff", "defer", "renew", "predicate", "callbacks"), (False, True)
                )
            ),
        )
