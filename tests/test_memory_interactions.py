"""Cross-check the generated model, static evidence and production commands."""
from collections import Counter
from itertools import product
import unittest

from tests import test_rust_compiler as native
from tools.translation_gate import fingerprint, load
from verification.practical import (
    memory_cases as cases, memory_campaign as campaign, memory_compare as compare,
    memory_interactions as model, release_memory as release,
)


def expected(p, flag):
    """Closed forms by input coordinates, independent of the heap interpreter."""
    family, *args, _ = p.name.replace("--1-", "-last-").split("-")
    if family == "cells":
        shape, use, drop, _, _ = args
        updated = flag and (use == "alias" or use == "first" and shape == "window")
        if drop == ("b" if updated else "a"):
            return "read"
        return 22 if updated else 12
    if family == "factory":
        _, _, copy, _, drop = args
        if copy == "False" and flag == (drop == "b"):
            return "read"
        return 22 if flag else 12
    if family == "rebinding":
        shape, use, _, _, match = args
        value = 11 + int(flag and (use == "alias" or shape == "window" and use == "original"))
        return "read" if value == int(match) else value
    if family == "region":
        _, use, _, _, offset = args
        if flag and use in ("saved", "sibling"):
            return "read"
        if not int(offset):
            return 0
        return 22 if use == "sibling" else 32 if flag and use == "fresh" else 12
    if family == "relocation":
        cap, _, use, _, offset = args
        if cap == "3" and flag and use in ("copy", "frozen"):
            return "read"
        return 11 + int(offset)
    if family == "ordering":
        op, i, reverse, _, _ = args
        if op == "sum" and i == "2":
            return "ambiguous" if flag else "trap"
        if reverse == "True":
            if flag:
                return "read"
            if op == "or":
                return 1
        if i == "2":
            return "trap"
        if op == "and" and i == "0" and reverse == "False":
            return 0
        if op == "or" and i == "last" and reverse == "False":
            return 1
        return "read" if flag else int(op != "and" or i == "last")
    if family == "entry":
        if args[0] in ("1", "2"):
            return "entry" if flag else "trap"
        return "read" if flag else 17
    if family == "borrow":
        return 12 if args[2] == "True" else "borrow"
    if family == "contract":
        _, use, drop, _, _ = args
        if (use == "view") == (drop == "a"):
            return "read"
        return 12 if use == "view" else 21
    if family == "transfer":
        alias, _, use, _ = args
        if not flag:
            return 21 if alias == "slice" else 17
        return 17 if use == "dst" else "transfer"
    raise ValueError(family)


class InteractionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = list(model.programs())

    def test_every_path_and_input(self):
        signatures = [compare.signature(p) for p in self.plan]
        self.assertEqual(fingerprint(signatures), load(release.REGRESSIONS)["plans"]["five"])
        self.assertEqual(len({p.source for p in self.plan}), 1212)
        self.assertEqual(sum(1 + p.checked for p in self.plan), 1512)
        for p in self.plan:
            args = (True, False) if p.checked else (p.name.endswith("-true"),)
            calls = [s.strip() for s in p.source.splitlines() if "_ = sample(" in s]
            self.assertEqual(calls, [f"_ = sample({str(flag).lower()})" for flag in args])
            for flag, path in zip(args, p.paths, strict=True):
                self.assertEqual(path.fault or path.value, expected(p, flag), p.name)
                self.assertFalse(path.outstanding, p.name)

    def test_false_safety_and_missing_evidence(self):
        for p in self.plan:
            row = dict(command="vet", errors=[], trace=[], reason="", result="safe")
            label = model.expectation(p)
            if label in ("valid", "trap"):
                self.assertFalse(campaign.issue(p, row), p.name)
                self.assertTrue(campaign.issue(p, dict(row, result="unsafe", trace=[1])), p.name)
                continue
            self.assertEqual(campaign.issue(p, row), "false safe", p.name)
            self.assertTrue(campaign.issue(p, dict(row, result="undetermined")), p.name)
            unknown = dict(row, result="undetermined", reason="limit")
            self.assertEqual(bool(campaign.issue(p, unknown)), p.checked or label in ("entry", "ambiguous"))
            if label in ("entry", "ambiguous"):
                self.assertTrue(campaign.issue(p, dict(row, result="unsafe", trace=[1])))
            elif p.checked:
                bad = dict(row, result="refused", errors=[[None, model.observation(p), "other error"]])
                self.assertTrue(campaign.issue(p, bad))
            else:
                site = model.observation(p)
                self.assertTrue(campaign.issue(p, dict(row, result="unsafe", trace=[1, site])))
                self.assertTrue(campaign.issue(p, dict(row, result="unsafe", trace=[site, site + 1])))

    def test_decision_counts_and_unresolved_stops(self):
        counts = Counter()
        for p in self.plan:
            if p.checked:
                continue
            label = model.expectation(p)
            if label in ("entry", "ambiguous"):
                continue
            result = "unsafe" if label == "invalid" else "safe"
            counts[p.family, "proc", "vet", label, result] += 1
        self.assertEqual(campaign.precision_losses(counts, "five"), {})
        counts["entry", "proc", "vet", "trap", "safe"] -= 1
        counts["factory", "proc", "vet", "invalid", "unsafe"] -= 1
        counts["ordering", "proc", "vet", "trap", "safe"] -= 1
        counts["rebinding", "proc", "vet", "valid", "safe"] -= 1
        counts["rebinding", "proc", "vet", "invalid", "unsafe"] -= 1
        self.assertEqual(campaign.precision_losses(counts, "five"),
                         {("entry", "trap"): 1, ("factory", "unsafe"): 1, ("ordering", "trap"): 1,
                          ("rebinding", "safe"): 1, ("rebinding", "unsafe"): 1})

    def test_positive_batches_preserve_declarations_and_exclude_stops(self):
        samples = []
        for family, checked, groups in model.native_groups(self.plan):
            total = 0
            for group in groups:
                proc = family in model.CONTRACTS
                source = cases.positive_batch(group, deferred_procs=not checked,
                                              procedure_families=(family,), checked_procs=proc)
                for p in group:
                    self.assertTrue(source.startswith(p.source.split("sample :: ", 1)[0]))
                    self.assertFalse(p.fault)
                    total += len(p.paths)
                    if proc:
                        with self.assertRaises(ValueError):
                            cases.positive_batch([p], checked_procs=True, staged=True)
                self.assertEqual(source.count(f'panic("{family}-'), sum(len(p.paths) for p in group))
            modes = (*release.PROFILES, "staged") if checked and not proc else release.PROFILES
            samples.extend([family, "", checked, mode, total] for mode in modes)
        self.assertEqual(release.native_counts("five", samples), 780)
        with self.assertRaises(ValueError):
            release.native_counts("five", samples[:-1])
        for p in self.plan:
            if p.fault:
                with self.assertRaises(ValueError):
                    cases.positive_batch([p], deferred_procs=not p.checked,
                                         procedure_families=(p.family,), checked_procs=p.family in model.CONTRACTS)


def record_program(freed, key="p.data", copy="y = x"):
    return f"""package main
Window :: struct {{ tag:int, data: []int }}
main :: proc() {{
    a := make([]int, 2)
    b := make([]int, 2)
    x := Window{{1, a[1:]}}
    y := Window{{2, b}}
    p := &y
    {copy}
    delete({freed})
    _ = {key}[0]
    delete({'a' if freed=='b' else 'b'})
}}
"""

def deferred(code):
    return f"""package main
{model.DROP}
probe :: proc(flag: bool) -> int {{
    a := make([]int, 2)
    b := make([]int, 2)
    n := 0
    saved := a[:]
    {{
        {code}
    }}
    drop(b, 1)
    return n
}}
main :: proc() {{
    _ = probe(true)
    _ = probe(false)
}}
"""


class InteractionCompilerTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def test_assignment_preserves_the_destination_address(self):
        plan = []
        for move, freed, key in product(("y = x", "x = y", "y = y"), "ab", ("p.data", "x.data")):
            observes_a = move == "y = x" or move == "y = y" and key == "x.data"
            invalid = observes_a == (freed == "a")
            plan.append(cases.Program("test", str((move, freed, key)), record_program(freed, key, move),
                                      (cases.Outcome(fault="read" if invalid else ""),), False))
        for p, row in zip(plan, compare.run(plan), strict=True):
            self.assertEqual(row["result"], "unsafe" if p.fault else "safe", p.name)
            if p.fault:
                self.assertIn("_ = ", p.source.splitlines()[row["trace"][-1] - 1])

    def test_rebinding_early_exit_and_reverse_cleanup(self):
        read = "defer { n = saved[0] }"
        variants = [
            ("defer delete(a)\n        " + read, True),
            (read + "\n        defer delete(a)", False),
            (read + "\n        saved = b[:]; drop(a,1)", True),
            (read + "\n        if flag { drop(a,1); delete(b); return n }; saved = b[:]; drop(a,1)", False),
            ("if flag { drop(a,1); delete(b); return n }\n        " + read +
             "\n        saved = b[:]; drop(a,1)", True),
            ("defer { n = b[0]; n = saved[0] }; drop(a,1)", False),
            ("defer { _ = a[1] }; drop(a,1)", False),
        ]
        plan = [cases.Program("test", code, deferred(code), (), True) for code, _ in variants]
        for vet in (False, True):
            for (code, good), row in zip(variants, compare.run(plan, through_vet=vet), strict=True):
                if good:
                    self.assertEqual(row["result"], "safe" if vet else "accepted", (code, row))
                else:
                    self.assertEqual(row["result"], "refused", (code, row))
                    (_, line, message), = row["errors"]
                    self.assertIn("requires a live owner", message)
                    self.assertIn("defer {", deferred(code).splitlines()[line - 1])

    def test_all_callback_windows_and_ambiguous_stops(self):
        windows = [p for p in model.callbacks() if "-window-" in p.name]
        stops = [p for p in (*model.ordering(), *model.entry())
                 if model.expectation(p) in ("entry", "ambiguous")
                 or p.name.startswith("ordering-sum-2-")]
        self.assertEqual((len(windows), len(stops)), (48, 28))
        plan = windows + stops
        counts = Counter()
        for p, row in zip(plan, compare.run(plan), strict=True):
            label = model.expectation(p)
            self.assertFalse(model.issue(p, row), (p.name, row))
            counts[label, row["result"]] += 1
            if label in ("entry", "ambiguous"):
                for changed in ([], [[lo + 1, hi, reason] for lo, hi, reason in row["stops"]],
                                [[lo, hi, "analysis budget"] for lo, hi, _ in row["stops"]]):
                    self.assertTrue(model.issue(p, dict(row, stops=changed)), p.name)
        self.assertEqual(counts, {("valid", "safe"): 24, ("invalid", "unsafe"): 24,
                                  ("trap", "safe"): 8, ("entry", "undetermined"): 12,
                                  ("ambiguous", "undetermined"): 8})

    def test_competing_stops_and_short_circuiting(self):
        names = {
            "ordering-or-2-True-True-True-false": "safe",
            "ordering-and-2-False-True-True-true": "safe",
            "ordering-and-2-True-True-True-true": "unsafe",
            "ordering-sum-2-True-True-True-true": "undetermined",
            "ordering-sum-2-False-False-False-true": "undetermined",
            "entry-1-changed-True-true": "undetermined",
            "entry-1-changed-True-false": "safe",
            "entry--1-changed-True-true": "unsafe",
        }
        plan = [p for p in (*model.entry(), *model.ordering()) if p.name in names]
        self.assertEqual({p.name for p in plan}, set(names))
        for p, row in zip(plan, compare.run(plan), strict=True):
            self.assertEqual(row["result"], names[p.name], p.name)
            self.assertFalse(model.issue(p, row), p.name)

    def test_recursive_factory_proofs_are_bounded(self):
        plan = [p for p in model.factories() if p.name.startswith("factory-4-") and not p.checked]
        for p, row in zip(plan, compare.run(plan), strict=True):
            self.assertEqual(row["result"], "unsafe" if p.fault else "safe", p.name)
            self.assertFalse(model.issue(p, row), p.name)
        deep = [cases.Program("test", p.name, p.source.replace("make_row(4,", "make_row(10000,"),
                              p.paths, False)
                for p in plan if p.name.startswith("factory-4-False-False-False-a-")]
        self.assertEqual(len(deep), 2)
        for row in compare.run(deep):
            self.assertEqual(row["result"], "undetermined", row)
            self.assertTrue(row["reason"])

    def test_witness_needs_right_owner_release_and_final_read(self):
        plan = [next(p for p in gen() if model.expectation(p) == "invalid" and not p.checked)
                for gen in (model.rows, model.factories, model.generations, model.ordering,
                            model.callbacks, model.relocation, model.entry)]
        for p, row in zip(plan, compare.run(plan), strict=True):
            self.assertEqual(row["result"], "unsafe", p.name)
            self.assertFalse(model.issue(p, row), p.name)
            messages = row["witness"]
            for i, text in enumerate(messages):
                if text.startswith(("Use of allocation", "Reset arena", "Release allocation",
                                    "Growth can relocate")):
                    changed = messages.copy()
                    changed[i] = "unrelated event"
                    self.assertEqual(model.issue(p, dict(row, witness=changed)), "wrong witness")
            lines = row["trace"][:-1] + [1]
            self.assertEqual(model.issue(p, dict(row, trace=lines)), "wrong witness")
            self.assertEqual(model.issue(p, dict(row, witness=messages[::-1])), "wrong witness")
