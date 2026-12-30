"""Bounded static conformance and independently evaluated positive controls."""

from collections import Counter
from dataclasses import replace
from itertools import product
import unittest

from tests import test_rust_compiler as native
from verification.practical import (
    memory_products as models,
    memory_campaign as campaign,
    memory_compare,
)


def by_name(generator, names):
    found = {p.name: p for p in generator() if p.name in names}
    if set(found) != set(names):
        raise ValueError(set(names) - set(found))
    return list(found.values())


class ModelTests(unittest.TestCase):
    def test_growth_identity_prefix_and_zeroing(self):
        h = models.Heap()
        h.buffer("a", (4, 5, 6), 4)
        h.bind("old", "a", 1)
        h.grow("a", 1)
        h.grow("a", 4)
        h.observe("old")
        self.assertEqual((h.value, h.fault), (0, ""))
        h.grow("a", 8, reserve=True)
        h.observe("a")
        self.assertEqual((h.value, h.fault), (4, ""))
        h.observe("old")
        self.assertEqual(h.fault, "read")
        h.delete("a")
        self.assertEqual(h.result().outstanding, ())

    def test_value_copy_vs_shared_row_and_saved_view(self):
        names = [
            "nested-" + form + "-0-index-replace-" + choose + "-a-fn"
            for form, choose in product(
                ("array", "flat", "shared", "slice", "record"), ("old", "saved")
            )
        ]
        for p in by_name(models.nested, names):
            shared = p.name.split("-")[1] in ("shared", "slice") and "-old-" in p.name
            self.assertEqual(
                tuple(x.fault or x.value for x in p.paths),
                (21 if shared else "read", "read"),
                p.name,
            )

    def test_wrong_acceptance_and_bad_evidence_are_detected(self):
        p, q = by_name(
            models.growth,
            ["growth-reserve-3-local-0-index-keep-" + k for k in ("true", "false")],
        )
        row = dict(result="safe", command="vet", reason="", trace=[], errors=[])
        self.assertEqual(campaign.issue(p, row), "false safe")
        self.assertEqual(campaign.issue(q, dict(row, result="unsafe")), "false unsafe")
        self.assertEqual(
            campaign.issue(p, dict(row, result="unsafe", trace=[1])), "wrong witness"
        )
        self.assertEqual(
            campaign.issue(p, dict(row, result="undetermined")), "missing explanation"
        )
        self.assertEqual(
            campaign.issue(p, dict(row, result="undetermined", reason="unsupported")),
            "",
        )
        f = replace(p, checked=True)
        self.assertEqual(
            campaign.issue(f, dict(row, command="transpile", result="accepted")),
            "missing fn rejection",
        )
        self.assertEqual(
            campaign.issue(
                f, dict(row, result="refused", errors=[(None, 1, "invalid interval")])
            ),
            "unrelated refusal",
        )
        self.assertEqual(
            campaign.issue(
                replace(q, checked=True),
                dict(row, result="undetermined", reason="lost proof"),
            ),
            "missing proof for valid fn",
        )

    def test_lost_decisions_are_separate_from_incorrect_decisions(self):
        counts = Counter()
        counts["mixed", "proc", "vet", "valid", "safe"] = 3831
        counts["mixed", "proc", "vet", "invalid", "unsafe"] = 2837
        counts["mixed", "proc", "vet", "invalid", "undetermined"] = 1
        self.assertEqual(
            campaign.precision_losses(counts, "four"), {("mixed", "unsafe"): 1}
        )
        counts["mixed", "proc", "vet", "invalid", "unsafe"] += 1
        self.assertEqual(campaign.precision_losses(counts, "four"), {})


class CompilerTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def verify(self, plan, *, precise=False):
        for through in (False, True):
            group = [p for p in plan if p.checked or not through]
            for p, row in zip(
                group, memory_compare.run(group, through_vet=through), strict=True
            ):
                with self.subTest(name=p.name, command=row["command"]):
                    self.assertEqual(campaign.issue(p, row), "", row)
                    if precise and p.checked:
                        self.assertEqual(row["result"] == "refused", p.fault, row)
                    if precise and not p.checked:
                        self.assertNotEqual(row["result"], "undetermined", row)

    def test_conditional_growth_keeps_the_right_cleanup(self):
        names = [
            f"growth-{op}-3-{shape}-1-index-{change}-fn"
            for op, shape, change in product(
                ("append", "reserve", "resize", "shrink"),
                models.SHAPES,
                ("save", "refresh"),
            )
        ]
        self.verify(by_name(models.growth, names), precise=True)

    def test_exact_iteration_and_loop_transfers(self):
        names = [
            f"loops-{i}-{op}-local-index-{drop}-False-{kind}"
            for i, op, drop, kind in product(
                (0, 1, 2, 3),
                ("skip", "break", "swap", "defer"),
                "ab",
                ("true", "false", "fn"),
            )
        ]
        self.verify(by_name(models.loops, names), precise=True)

    def test_exact_index_short_circuit_only_prunes_when_decisive(self):
        plans = []
        for drop in "ab":
            names = [f"loops-{i}-swap-local-index-{drop}-False-fn" for i in (0, 1)]
            zero, one = by_name(models.loops, names)
            for guard, skip in (
                ("i == 0", True),
                ("i != 0", False),
                ("flag || i == 0", True),
                ("flag && i != 0", False),
                ("flag || i == 1", None),
                ("flag && i != 1", None),
            ):
                # The last two guards depend on the unknown flag. Each
                # selection of the released owner has one failing path.
                paths = (
                    (zero.paths[0], one.paths[1])
                    if skip is None
                    else (zero.paths if skip else one.paths)
                )
                source = one.source.replace("!flag && i == 1", guard)
                self.assertNotEqual(source, one.source)
                plans.append(
                    replace(one, name=drop + guard, source=source, paths=paths)
                )
        self.verify(plans, precise=True)

    def test_reassigned_or_aliased_endpoint_is_not_constant(self):
        (template,) = by_name(models.loops, ["loops-1-swap-local-index-a-False-fn"])
        (zero,) = by_name(models.loops, ["loops-0-swap-local-index-a-False-fn"])
        plans = []
        for edit in ("limit = 0", "p := &limit; p^ = 0", "if flag { limit = 0 }"):
            source = template.source.replace("limit := 1", "limit := 1; " + edit)
            paths = (
                zero.paths if "flag" not in edit else (zero.paths[0], template.paths[1])
            )
            plans.append(replace(template, name=edit, source=source, paths=paths))
        self.verify(plans, precise=True)

    def test_forwarded_allocations_are_still_distinct(self):
        names = [
            f"compose-{source}-True-forward-field-1-conditional-{drop}-{suffix}"
            for source, drop, suffix in product(
                ("tuple", "named", "generic", "callback"), "ab", ("fn", "false", "true")
            )
        ]
        plan = by_name(models.compositions, names)
        for p in plan:
            self.assertEqual(p.fault, "-a-" in p.name, p.name)
        self.verify(plan, precise=True)

    def test_early_exits_defer_and_actual_return_order(self):
        names = [
            f"exits-row-generic-a-False-{flow}-{when}-{suffix}"
            for flow, when, suffix in product(
                ("early", "switch", "block", "continue"),
                ("read-first", "delete-first", "eager", "saved"),
                ("true", "false", "fn"),
            )
        ]
        self.verify(by_name(models.returns, names), precise=True)

    def test_independent_specializations(self):
        names = [
            f"specialize-{typ}-{order}-forward-{release}-left-1-True-fn"
            for typ, order, release in product(
                ("int", "u8", "i32", "u16"), ("first", "last"), ("a", "b", "late")
            )
        ]
        self.verify(by_name(models.specialties, names), precise=True)

    def test_map_rows_and_shallow_keys(self):
        names = [
            f"maps-7-{action}-{when}-index-1-{drop}-{flag}"
            for action, when, drop, flag in product(
                ("replace", "remove", "clear", "other"),
                ("before", "after", "alias"),
                "ab",
                ("true", "false"),
            )
        ]
        self.verify(by_name(models.maps, names), precise=True)
        names = [
            f"keys-{op}-{edit}-early-22-{flag}"
            for op, edit, flag in product(
                ("copy", "union", "difference", "clone"),
                ("erase", "clear"),
                ("true", "false"),
            )
        ]
        cases = by_name(models.keys, names)
        for p in cases:
            self.assertEqual(p.fault, p.name.endswith("-false"))
        self.verify(cases, precise=True)

    def test_arena_generations_and_repaired_header(self):
        names = [
            f"arena-local-index-0-reset-{action}-{flag}"
            for action, flag in product(
                ("old", "other", "replace", "saved"), ("true", "false")
            )
        ]
        self.verify(by_name(models.arenas, names), precise=True)

    def test_limits_and_independent_witness(self):
        plan = by_name(
            models.budgets,
            ["budget-9-index-local-a-True-" + s for s in ("true", "false", "fn")],
        )
        rows = list(memory_compare.run(plan))
        self.assertEqual([r["result"] for r in rows], ["safe", "unsafe", "refused"])
        for p, row in zip(plan, rows, strict=True):
            self.assertEqual(campaign.issue(p, row), "", row)

    def test_same_path_cache_replay(self):
        results = list(campaign.replay_cache())
        self.assertEqual(len(results), 100)
        self.assertTrue(
            {"safe", "unsafe", "accepted", "refused"} <= {r for _, _, r in results}
        )


class MixedTests(unittest.TestCase):
    def test_reviewed_inputs(self):
        for index, (gen, n, fn_bad, proc_bad) in enumerate(
            [
                (models.round_one, 7488, 1444, 2016),
                (models.round_two, 6336, 1248, 1536),
                (models.round_three, 2640, 336, 992),
                (campaign.mixed.cases, 10002, 1885, 2838),
            ]
        ):
            with self.subTest(family=gen.__name__):
                cases = list(gen())
                self.assertEqual(len(cases), n)
                self.assertEqual(len({p.name for p in cases}), n)
                self.assertEqual(len({p.source for p in cases}), n)
                self.assertFalse(any(x.outstanding for p in cases for x in p.paths))
                invalid = Counter(p.checked for p in cases if p.fault)
                self.assertEqual(invalid, {True: fn_bad, False: proc_bad})
                # Every procedure case in this frozen corpus must remain decidable.
                totals = Counter((p.family, p.fault) for p in cases if not p.checked)
                expected = {
                    family: (totals[family, False], totals[family, True])
                    for family, _ in totals
                }
                part = ("one", "two", "three", "four")[index]
                self.assertEqual(campaign.MIN_DECISIONS[part], expected)
                peers = {p.name: p.paths[0] for p in cases if not p.checked}
                for p in cases:
                    if p.checked:
                        self.assertEqual(
                            tuple(peers[p.name[:-2] + k] for k in ("true", "false")),
                            p.paths,
                        )
                    if p.fault:
                        self.assertTrue(campaign.observation_sites(p), p.name)

    def test_reproducible_sequences_and_guarded_actions(self):
        mixed = campaign.mixed
        self.assertEqual(list(mixed.scenarios(16)), list(mixed.scenarios(20))[:16])
        self.assertNotEqual(list(mixed.scenarios(16)), list(mixed.scenarios(16, 23)))
        used = {op.kind for s in mixed.scenarios(40) for op in s.actions}
        self.assertEqual(used, set(mixed.OPS))
        op = mixed.Operation("renew", "yes", "a", 0)
        s = mixed.Scenario(1, 0, (op,), "local", "index", "b", "after")
        yes, no, both = s.entries()
        self.assertTrue(yes.fault)
        self.assertEqual(no.paths[0].value, 12)
        self.assertEqual(both.paths, yes.paths + no.paths)
        # A deferred store observes y after it is updated, before the block exits.
        repaired = replace(s, actions=(op, mixed.Operation("deferred", "yes", "a", 2)))
        self.assertEqual([x.value for x in repaired.entries()[-1].paths], [33, 12])

    def test_reducer_rechecks_oracle_and_preserves_fault(self):
        from unittest.mock import patch

        mixed = campaign.mixed
        actions = (
            mixed.Operation("copy", "no", "b", 0),
            mixed.Operation("renew", "yes", "a", 0),
            mixed.Operation("offset", "all", "b", 0),
        )
        scenario = mixed.Scenario(1, 1, actions, "row", "index", "b", "now")
        p = scenario.entries()[0]
        self.assertTrue(p.fault)
        row = dict(command="vet", result="safe", mismatch="false safe")
        with patch.object(
            memory_compare, "run", side_effect=lambda *a, **kw: iter([row])
        ):
            result = campaign.reduce_row(p, row, scenario)
        self.assertEqual(len(result["scenario"]["actions"]), 1)
        self.assertEqual(result["scenario"]["actions"][0]["kind"], "renew")
        self.assertEqual(result["paths"][0]["fault"], "read")
        with self.assertRaises(ValueError):
            mixed.reduce_actions(scenario, lambda s: False)

    def test_missing_positions_fail_as_a_record(self):
        p = next(models.loops())
        err = {"type": "error", "code": None, "pos": None, "msgs": ["no source"]}
        row = memory_compare.evaluate(p, 1, {"errors": [err]}, src="input")
        self.assertEqual(row["result"], "failed")
        self.assertEqual(campaign.issue(p, row), "command failed")


class MixedCompilerTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    verify = CompilerTests.verify

    def test_composed_controls_and_conditional_renewals(self):
        numbers = {322, 1734, 1885, *range(0, 64, 3)}
        group = [
            p
            for s in campaign.mixed.scenarios(1886)
            if s.number in numbers
            for p in s.entries()
        ]
        self.assertEqual(len(group), 3 * len(numbers))
        self.verify(group, precise=True)
