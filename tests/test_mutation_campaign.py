"""Check the Stage 6 panel with the real compiler and replay the isolated edits."""
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from verification.practical import mutation_campaign as m
from verification.practical import checks as ch, mutation_probes as probes, mutation_set as edits


class ProductionProbes(unittest.TestCase):
    def test_runtime_profiles(self):
        binary = ch.rust_binary()
        for job in m.panels()[1]:
            if job.command == "run":
                for profile in ("checked", "no-assert", "unchecked"):
                    current = replace(job, profile=profile)
                    with self.subTest(job=current.label):
                        observed = m.observe(current, binary)
                        self.assertEqual(observed, dict.fromkeys(ch.HISTORIES, m.expected(current)))

    def test_deferred_reads_and_reversed_order(self):
        binary = ch.rust_binary()
        jobs = [j for j in m.panels()[1] if j.command == "vet"]
        self.assertEqual([j.status for j in jobs], ["safe", "unsafe", "safe", "rejected"])
        for job in jobs:
            with self.subTest(job=job.label):
                observed = m.observe(job, binary)
                self.assertEqual(observed, dict.fromkeys(ch.HISTORIES, m.expected(job)))


class Measurement(unittest.TestCase):
    def setUp(self):
        self.start, self.full = m.panels()
        self.edits = {e.name: e for e in m.ALL}

    def test_frozen_panels_and_groups(self):
        self.assertEqual((len(self.start), len(self.full)), (3, 10))
        self.assertEqual((len(edits.TRIALS), len(edits.RESERVED), len(edits.CONTROLS)), (12, 6, 2))
        self.assertEqual(len(self.edits), 20)
        plan = m.definition()
        self.assertEqual(plan["edits"], "889acc286b62076538a1b0487f212f50b42730197877914c24946f61a2025501")
        self.assertEqual(plan["initial"], "0badf9ad43674b598cee9276435d730804c0f521977198fbcca7850c03e993ba")
        self.assertEqual(plan["expanded"], "c653eccfc04bd0107d21ed6290bcbd62e463e2e949759941e30bca9da210080a")
        for group in (edits.TRIALS, edits.RESERVED):
            self.assertEqual({e.area for e in group}, set(m.AREAS))

    def test_only_exact_first_witness_counts(self):
        for edit in edits.TRIALS + edits.RESERVED:
            with self.subTest(edit=edit.name):
                i, = [i for i, j in enumerate(self.full) if probes.witness(edit.name, j)]
                expected = probes.witness(edit.name, self.full[i])
                rows = m.passing(self.full[:i+1])
                correct = rows[-1][1]
                record = dict(kind="built", rows=rows)
                rows[-1][1] = dict.fromkeys(ch.HISTORIES, expected)
                self.assertEqual(m.classify(edit, self.full, record), "detected")
                rows[-1][1]["warm"] = correct["warm"]
                self.assertEqual(m.classify(edit, self.full, record), "inconclusive")
                for unrelated in ({"inconclusive": "TimeoutExpired"}, {"output": ["wrong"]},
                                  {"verdict": "safe"}, dict(expected, line=999)):
                    rows[-1][1] = dict.fromkeys(ch.HISTORIES, unrelated)
                    if rows[-1][1] != correct:
                        self.assertEqual(m.classify(edit, self.full, record), "inconclusive")

    def test_survivors_need_all_observations(self):
        good = m.passing(self.full)
        change = edits.TRIALS[0]
        record = dict(kind="built", rows=good)
        self.assertEqual(m.classify(change, self.full, record), "surviving")
        self.assertEqual(m.classify(self.edits["comment-only"], self.full, record), "equivalent")
        for bad in ([], good[1:], good[:-1], good*2, [[good[0][0], {"cold": {}}]]):
            with self.assertRaises(ValueError):
                m.classify(change, self.full, dict(record, rows=bad))
        good[0][1] = dict.fromkeys(ch.HISTORIES, {"output": ["wrong"]})
        with self.assertRaises(ValueError):
            m.classify(change, self.full, record)
        with self.assertRaises(ValueError):
            m.classify(change, self.full, dict(record, kind="unbuildable"))

    def test_rust_error_requires_a_primary_span_on_the_edit(self):
        edit = self.edits["index-width"]
        span = dict(file_name="src/"+edit.file, is_primary=True, line_start=21)
        def classify(location, level="error"):
            payload = dict(level=level, message="example", spans=[location])
            return m.rust_error([{"reason": "compiler-message", "message": payload}], edit, 20)["kind"]
        self.assertEqual(classify(span), "unbuildable")
        self.assertEqual(classify(span, "warning"), "inconclusive")
        for changed in (dict(is_primary=False), dict(file_name="other/src/"+edit.file),
                        dict(line_start=19), dict(line_start=23)):
            self.assertEqual(classify(dict(span, **changed)), "inconclusive")
        self.assertEqual(m.rust_error([], edit, 20)["kind"], "inconclusive")

    def test_bad_exits_and_malformed_diagnostics(self):
        job = self.start[1]
        valid = subprocess.CompletedProcess([], 0, "price=+17!\n", '{"error_count":0,"errors":[]}\n')
        with patch.object(subprocess, "run", side_effect=[
                subprocess.TimeoutExpired("test", 1), subprocess.CompletedProcess([], 0, valid.stdout, "{")]):
            observed = m.observe(job, Path("unused"))
        self.assertEqual(observed, {"cold": {"inconclusive": "TimeoutExpired"},
                                    "warm": {"inconclusive": "JSONDecodeError"}})
        sample = m.observation(job, valid, None)
        self.assertEqual(sample, m.expected(job))
        for code, out, err in [(1, valid.stdout, valid.stderr), (0, valid.stdout.rstrip(), valid.stderr),
                               (0, valid.stdout, '{"error_count":1,"errors":[]}')]:
            result = subprocess.CompletedProcess([], code, out, err)
            self.assertIn("inconclusive", m.observation(job, result, None))

    def test_wrong_source_or_verdict_is_not_an_unsafe_trace(self):
        job = next(j for j in self.full if j.status == "unsafe")
        src = Path("main.thor").resolve()
        trace = dict(pos=dict(file=str(src), line=8), message="Use of allocation 1 after its release.")
        for verdict, steps in (("safe", [trace]), ("unsafe", []),
                               ("unsafe", [dict(trace, pos=dict(file="elsewhere", line=8))])):
            info = dict(verdict=verdict, trace=steps, undetermined=[])
            packet = dict(memory_safety=info, errors=[], error_count=0)
            result = subprocess.CompletedProcess([], 3, "", json.dumps(packet))
            self.assertIn("inconclusive", m.observation(job, result, src))

    def test_interruption_restores_edit_and_old_reports_are_preserved(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            edit = edits.TRIALS[0]
            src = root/"rust/src"/edit.file
            src.parent.mkdir(parents=True)
            src.write_text(edit.old)
            with patch.object(m, "build", side_effect=subprocess.TimeoutExpired("cargo", 1)):
                record = m.experiment(root, edit, self.start, "unused")
            self.assertEqual(record["kind"], "inconclusive")
            self.assertEqual(src.read_text(), edit.old)
            with self.assertRaises(FileExistsError):
                m.measure(src)
            self.assertEqual(src.read_text(), edit.old)

    def test_replay_and_accounting(self):
        m.verify(m.ARCHIVE)
        report = ch.load(m.ARCHIVE)
        groups = report["groups"]
        self.assertEqual(groups["initial"]["totals"]["detected"], 6)
        self.assertEqual(set(groups["retest"]["outcomes"]), {
            "exclude-first", "lose-argument-text", "range-width",
            "first-owner-only", "omit-temporary-cleanup", "forward-exit"})
        for group in ("retest", "reserved"):
            self.assertEqual(groups[group]["totals"]["detected"], 6)
        self.assertEqual(groups["controls"]["totals"]["unbuildable"], 1)
        self.assertEqual(groups["controls"]["totals"]["equivalent"], 1)

    def test_fresh_report_validation(self):
        # Exercise the checks themselves, separately from the published digest.
        with tempfile.TemporaryDirectory() as name, patch("builtins.print"):
            path = Path(name)/"test.json"
            source = m.revision(ch.ROOT)
            for fault in ("none", "revision", "controls", "order", "totals", "cold", "rust",
                          "repeat", "build", "reserved", "wrong-edit", "relabel", "comment"):
                packet = ch.load(m.ARCHIVE)
                packet["source"] = source
                groups = packet["groups"]
                guard = groups["controls"]["outcomes"]["bad-rust-type"]
                guard["line"] = m.edit_line(self.edits["bad-rust-type"])
                reserved = groups["reserved"]["outcomes"]
                first = reserved["exclude-last"]
                if fault == "revision":
                    packet["source"] = "0"*64
                elif fault == "controls":
                    packet["baseline"].pop()
                elif fault == "order":
                    packet["plan"]["order"].reverse()
                elif fault == "totals":
                    groups["initial"]["totals"]["surviving"] = 0
                elif fault == "cold":
                    first["rows"][-1][1]["cold"] = {"output": ["other"]}
                elif fault == "rust":
                    guard["line"] += 1
                elif fault == "repeat":
                    groups["retest"]["outcomes"].pop("range-width")
                elif fault == "build":
                    first["compiler"] = packet["clean"]
                elif fault == "reserved":
                    del groups["reserved"]
                elif fault == "wrong-edit":
                    first["rows"] = groups["retest"]["outcomes"]["exclude-first"]["rows"]
                elif fault == "relabel":
                    first["result"] = "equivalent"
                    groups["reserved"]["totals"] = m.totals(reserved)
                elif fault == "comment":
                    groups["controls"]["outcomes"]["comment-only"]["rows"].pop()
                ch.save(path, packet)
                if fault == "none":
                    m.verify(path)
                else:
                    with self.subTest(fault=fault), self.assertRaises(ValueError):
                        m.verify(path)
