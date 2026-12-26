"""The proof boundary must not change implicitly when a model or compiler changes."""
from copy import deepcopy
import json
import subprocess
import sys
import unittest

from tools import check_semantics as spec, translation_boundary as boundary, translation_coverage as coverage
from tools.check_vet_source import kernel
from tests.test_translation_frontend import modules


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = spec.read()
        cls.review = coverage.load_review()
        cls.ledger = boundary.load(boundary.LEDGER)
        cls.cases = boundary.load(boundary.CASES)
        cls.src = (spec.ROOT/'frontend/main.odin').read_text(encoding='utf8')

    def validate(self, ledger=None, cases=None, src=None):
        return boundary.validate(ledger if ledger is not None else self.ledger,
                                 cases if cases is not None else self.cases,
                                 self.rules, self.review, self.src if src is None else src)

    def test_total_assignment_and_no_credit_for_review(self):
        roles = self.validate()
        self.assertEqual(set(roles), set(self.review['goals']))
        report = coverage.inventory(self.rules, review=self.review)
        counts = coverage.counts(report['rules'].values())
        boundary.attach(report, self.rules, self.review)
        self.assertEqual(counts, coverage.counts(report['rules'].values()))
        self.assertEqual(set(self.cases['contracts']),
                         {c for r in report['rules'].values() for c in r['boundary']['cases']})
        for key, row in report['rules'].items():
            self.assertEqual(set(row['obligations']), set(self.review['goals'][key]))
            self.assertEqual(row['boundary']['role'], roles[key])
            self.assertTrue(row['boundary']['review'])
            self.assertFalse(set(row['boundary']['groups']) & {'audit', 'proof'})
        for k in ['Fragment.total', 'Fragment.sound', 'viaCheck', 'trans', 'compose', 'deterministic']:
            claim = report['theorems']['ThorBoundary.' + k]
            self.assertEqual(claim['role'], 'model-helper')
            self.assertEqual(claim['obligations'], [])

    def test_rule_queries_and_exclusions(self):
        raw = subprocess.check_output([sys.executable, 'tools/check_semantics.py', '--json'], cwd=spec.ROOT)
        report = json.loads(raw)
        for key, role in [('names-scope','input'), ('eval-order','core'),
                          ('contract-check','static'), ('emit-sdk','delivery'), ('vet-verdict','companion')]:
            self.assertEqual(report['rules'][key]['boundary']['role'], role)
        index = report['rules']['index-sequence']['boundary']
        self.assertIn('dispatch', index['review'])
        self.assertIn('render/indexed-store', index['cases'])
        self.assertIn('runtime', index['review'])
        for name, restriction in [('boundary/native-asm','opaque'), ('syntax/external','external-contract'),
                                  ('effect/unclassified','unsupported'), ('boundary/bad','rejection')]:
            for key in self.cases['contracts'][name]['rules']:
                self.assertEqual(report['rules'][key]['boundary']['restrictions'][name], restriction)

    def test_lost_or_weakened_assumptions(self):
        for change, message in [
            (lambda d: d.update(schema=True), 'schema'),
            (lambda d: d.update(verified=True), 'schema'),
            (lambda d: d['assumptions'].pop('printing'), 'missing assumption'),
            (lambda d: d['assumptions']['dispatch'].update(kind='external'), 'dispatch'),
            (lambda d: d['assumptions']['runtime'].update(retire='  '), 'runtime'),
            (lambda d: d['assumptions']['cache'].update(complete=True), 'cache'),
            (lambda d: d['origins'].pop('sdk'), 'origins'),
            (lambda d: d['surfaces'].pop('optional'), 'surfaces'),
            (lambda d: d['surfaces']['sets'].append('unknown'), 'sets'),
            (lambda d: d['surfaces']['proof'].append('logic'), 'proof'),
            (lambda d: d['surfaces'].update(audit=[]), 'audit'),
            (lambda d: d['roles']['static'].remove('binding-slice'), 'rules'),
            (lambda d: d['roles']['companion'].append('binding-slice'), 'rules'),
            (lambda d: d['roles']['core'].append('extra-rule'), 'rules'),
        ]:
            changed = deepcopy(self.ledger)
            change(changed)
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                self.validate(ledger=changed)

    def test_native_packet_and_field_drift(self):
        for name in ['type_assert_check', 'by_ptr', 'subtype_field', 'partial', 'using_field']:
            changed = deepcopy(self.ledger)
            group = 'frame' if name == 'using_field' else 'metadata'
            changed['fields']['Info'][group].remove(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'Info'):
                self.validate(ledger=changed)
        for field in ['new_flag: bool,', 'subtype_field: bool,', 'a, b: int,', 'unexpected syntax']:
            text = self.src.replace('Info :: struct {', 'Info :: struct {\n    '+field)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'Info'):
                self.validate(src=text)
        with self.assertRaisesRegex(ValueError, 'Output'):
            self.validate(src=self.src.replace('migration_file_tags:', 'other_tags:'))

    def test_cannot_drop_a_case_or_relabel_a_goal(self):
        for change, message in [
            (lambda d: d['assumptions'].pop(), 'scope assumptions'),
            (lambda d: d['judgments']['fn-tail'].update(reject='always'), 'fn-tail'),
            (lambda d: d['judgments']['emit-private']['obligations'].pop(), 'emit-private'),
            (lambda d: d['contracts'].pop('boundary/native-asm'), 'case contract'),
            (lambda d: d['contracts']['render/indexed-store']['obligations'].pop(), 'case contract'),
            (lambda d: d['contracts']['operator/power'].update(rules=['program-odin']), 'case contract'),
        ]:
            changed = deepcopy(self.cases)
            change(changed)
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                self.validate(cases=changed)

    def test_checkers_are_reviewed_separately(self):
        paths = {p for p, row in self.review['sources'].items() if row['group'] == 'audit'}
        self.assertGreaterEqual(paths, {'tools/translation_scope.py', 'tools/translation_coverage.py',
                                        'tools/scope_ast/src/main.rs', 'tools/check_vet_proof.py',
                                        'docs/validation/translation-boundary.json'})
        for change, message in [
            (lambda r: r.update(schema=True), 'schema'),
            (lambda r: r['sources']['tools/translation_scope.py'].update(sha256='0'*64), 'surface changed'),
            (lambda r: r['sources']['tools/translation_coverage.py'].update(group='output'), 'audit inputs'),
            (lambda r: r['sources']['rust/src/access.rs'].update(group='proof'), 'reserved group'),
            (lambda r: r['sources']['rust/src/lower.rs'].update(group='ancillary'), 'reserved group'),
            (lambda r: r['sources']['proofs/ThorBoundary.lean'].update(group='output'), 'reserved group'),
            (lambda r: r['groups']['proof'].append('program-odin'), 'audit inputs'),
            (lambda r: r['dispatch'][0]['rules'].append(r['dispatch'][0]['rules'][0]), 'attribution'),
        ]:
            r = deepcopy(self.review)
            change(r)
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                coverage.check_surface(r, spec.ROOT, set(r['goals']))


class Contract(unittest.TestCase):
    def test_observable_counterexamples_in_kernel(self):
        with kernel(modules('ThorBoundary')) as (run, script):
            script.write_text(NEGATIVES, encoding='utf8')
            run(str(script))


NEGATIVES = r"""
import ThorBoundary
open ThorBoundary
namespace Counterexamples
inductive Exit where
  | returned (n : Nat) | trap | diverges
  deriving DecidableEq
abbrev Run := List Nat × Exit
def good : Run := ([1,2], .returned 42)
def meaning (runs : List Run) : Meaning Unit Unit Bool Bool Run where
  valid := fun _ _ => True
  api := fun _ _ => true
  permits := fun _ _ _ => True
  observes := fun _ _ _ o => o ∈ runs

def src := meaning [good]
def preserves (target : Meaning Unit Unit Bool Bool Run) := Refines src target () () ()

example : ¬preserves (meaning []) := by
  intro h
  obtain ⟨o, ho⟩ := h.progress true trivial
  exact List.not_mem_nil ho

example : ¬preserves {src with valid := fun _ _ => False} := fun h => h.valid
example : ¬preserves {src with api := fun _ _ => false} := by
  intro h
  have bad : false = true := h.interface_eq
  contradiction
example : ¬preserves {src with permits := fun _ _ i => i = false} := by
  intro h
  have bad : true = false := h.accepts true trivial
  contradiction

-- A good possible outcome cannot mask a second, forbidden one.
theorem badRun (x : Run) (different : x ≠ good) : ¬preserves (meaning [good,x]) := by
  intro h
  have bad := h.allowed false trivial x (by change x ∈ [good,x]; simp)
  exact different (List.mem_singleton.mp bad)

example : ¬preserves (meaning [good,([2,1],.returned 42)]) := badRun _ (by decide)
example : ¬preserves (meaning [good,([1,1,2],.returned 42)]) := badRun _ (by decide)
example : ¬preserves (meaning [good,([1,2],.returned 41)]) := badRun _ (by decide)
example : ¬preserves (meaning [good,([1,2],.trap)]) := badRun _ (by decide)
example : ¬preserves (meaning [good,([1,2],.diverges)]) := badRun _ (by decide)

-- Resolving an allowed source choice is legal.
example : Refines (meaning [good,([], .trap)]) src () () () := by
  refine ⟨trivial,rfl,fun _ _ => trivial,fun _ _ => ⟨good, List.mem_cons_self ..⟩,?_⟩
  intro _ _ o ok
  exact List.mem_cons.mpr (.inl (List.mem_singleton.mp ok))

def declines (_ _ _ _ : Unit) := Verdict.unsupported
example : Sound src src declines := by
  intro _ _ _ _ _ h
  cases h
example : ¬Correct src src (fun _ _ => none) := by
  intro h
  obtain ⟨_, bad, _⟩ := h () () trivial
  contradiction

-- Quantify over the actual configuration and output, even when there
-- exists some different target that could be verified.
def bit : Meaning Bool Bool Unit Unit Bool where
  valid := fun _ _ => True
  api := fun _ _ => ()
  permits := fun _ _ _ => True
  observes := fun c p _ o => (c != p) = o
def copy (_ p : Bool) := some p
theorem same : Correct bit bit copy := by
  intro _ p _
  exact ⟨p, rfl, trivial, rfl, fun _ _ => trivial, fun _ _ => ⟨_, rfl⟩, fun _ _ _ h => h⟩
example : Correct bit bit (fun c s => (copy c s).bind (copy c)) := compose same same
example : ¬Correct bit bit (fun c p => some (if c then !p else p)) := by
  intro h
  obtain ⟨t, eq, refines⟩ := h true false trivial
  have ht : true = t := Option.some.inj eq
  subst t
  have bad : true = false := refines.allowed () trivial false rfl
  contradiction

def rejected (img : Option Unit) (ds : List Nat) :=
  Rejects (fun (_ _ : Unit) => True) (fun _ _ d => d = 42) (fun _ _ => (img,ds))
example : ¬rejected none [] := by
  intro h
  obtain ⟨_,mem,_⟩ := (h () () trivial).2
  exact List.not_mem_nil mem
example : ¬rejected (some ()) [42] := by
  intro h
  have bad : some () = none := (h () () trivial).1
  contradiction
example : ¬rejected none [11] := by
  intro h
  obtain ⟨d,mem,eq⟩ := (h () () trivial).2
  have bad : 42 = 11 := eq.symm.trans (List.mem_singleton.mp mem)
  contradiction
example : rejected none [42] := fun _ _ _ => ⟨rfl,42,List.mem_cons_self ..,rfl⟩

open ThorTranslation
example : Fragment.verify () (.fixed false 1 3 (-1)) (.direct false 1 3 2) () = .verified := by decide
example : Fragment.verify () (.fixed false 1 3 (-1)) (.direct false 1 3 1) () = .unsupported := by decide
example : Fragment.verify () (.element false 1 2) (.subscript false 2 1) () = .unsupported := by decide
example : ¬Correct (Fragment.meaning source) (Fragment.meaning target)
    (fun _ _ => some (.literal false 1 1 2 .gt .le)) := by
  intro h
  obtain ⟨t, eq, refines⟩ := h () (.constant true false 1 1 2) trivial
  have ht : Target.literal false 1 1 2 .gt .le = t := Option.some.inj eq
  subst t
  let i : Inputs := ⟨fun _ => ThorSemantics.done 0, fun _ => ThorSemantics.stop .trap⟩
  have bad : (Except.ok (Result.flag true) : Except ThorSemantics.Stop Result) =
      .ok (.flag false) := congrArg Prod.fst
        (refines.allowed (i, {}) trivial (.ok (.flag false), {}) rfl)
  cases bad
end Counterexamples
"""
