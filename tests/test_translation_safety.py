"""Exercise the same closed-buffer program in Thor, Odin and the Lean checkers."""

from dataclasses import replace
from pathlib import Path
import shutil
import unittest

from tests import test_rust_compiler as base
from tests.test_translation_composition import corrupt
from tools import verify_translation as verify
from tools.translation_flow import HEADER
from tools.translation_pair import replay as check_names
from tools.translation_project import collect

FIX = Path(__file__).parent / 'fixtures/composition'
# (observable lines, also covered by the joint vet projection)
CASES = {
    'unwind': (['17', '2'], True),
    'subviews': (['7', '7'], True),
    'cut_clone': (['6', '7'], True),
    'owners': (['3', '7'], True),
    'temp': (['item 4'], False),
    'move': (['3'], False),
    'cleared': (['3'], False),
}
CHANGES = {
    'subviews': [('1', '0'), ('2', '3'), ('cleanup', 'ignore')],
    'unwind': [('return', ''), ('delete', 'print'), ('true', 'false')],
    'cut_clone': [('duplicate', 'other'), ('cleanup', ''), ('7', '6')],
    'temp': [('destroy', ''), ('capture', 'copy'), ('4', '5')],
}


class Safety(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def test_native(self):
        for name, (lines, _) in CASES.items():
            self.source.write_bytes((FIX / name / 'main.thor').read_bytes())
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(name=name, flags=flags):
                    result = self.invoke('rust', flags=flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout.splitlines(), lines)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_certificates(self):
        modules = (*verify.PROJECT_MODELS, 'VetFloor', 'VetCall', 'VetScope', 'VetCompose',
                   'VetWorkers', 'ThorRegions', 'ThorContracts')
        with verify.kernel(modules) as (lean, script):
            lean(str(FIX / 'safety.lean'))
            lean(str(FIX / 'regions.lean'))
            for name, (_, joint) in CASES.items():
                with self.subTest(name=name):
                    project = collect(base.RUST, FIX / name, verify.Unit, cache=self.root / 'cache')
                    project.replay(lean, script)
                    result = check_names(base.RUST, project, lean, script)
                    self.assertEqual(result['status'], 'checked', result)
                    self.assertTrue(project.buffers)
                    self.assertEqual(project.vet_projection, joint)
                    if name not in CHANGES:
                        continue
                    # Check a negative proposition for each changed target.
                    # A timeout, Python exception or parser error fails this test.
                    proofs = []
                    for i, (before, after) in enumerate(CHANGES[name]):
                        plan = corrupt(project.plans['main.thor'], before, after)
                        bad = replace(project, plans={**project.plans, 'main.thor': plan})
                        proofs.append(f'namespace M{i}\n' + bad.code(negative=True) + f'end M{i}\n')
                    script.write_text(HEADER + ''.join(proofs), encoding='utf-8')
                    lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_erased_contract(self):
        # Replay whole token ledgers, including signatures, caller, stores,
        # release order and imports. This rule has a narrower grammar than
        # general project replay and doesn't promote a project verdict.
        from tools.translation_flow import canon, words

        source = (FIX / 'erased' / 'main.thor').read_text(encoding='utf-8')
        modules = (*verify.PROJECT_MODELS, 'VetFloor', 'VetCall', 'VetScope', 'VetCompose',
                   'VetWorkers', 'ThorRegions', 'ThorContracts')
        with verify.kernel(modules) as (lean, script):
            for permission, final in [('exclusive', 'consume'), ('write', 'take')]:
                raw = source.replace('.exclusive', '.' + permission).replace('.consume', '.' + final)
                self.source.write_text(raw, encoding='utf-8')
                for flags in ([], ['-disable-assert'], base.UNCHECKED):
                    with self.subTest(clause=permission, final=final, flags=flags):
                        result = self.invoke('rust', flags=flags)
                        self.assertEqual(result.returncode, 0, result.stderr)
                proc = self.invoke('rust', command='transpile', directory=True)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                output = Path(proc.stdout.strip()) / 'main.odin'
                src = [w.text for w in canon(raw)]
                dst = [w.text for w in canon(output.read_text(encoding='utf-8'), target=True)]
                text = f'''import ThorContracts
open ThorClause
def u : ThorClause.Unit := ⟨[
  ⟨"peek","src",.read,[⟨1,none⟩],false⟩,
  ⟨"edit","xs",.{permission},[⟨1,some 12⟩],false⟩,
  ⟨"release","xs",.{final},[],true⟩],"data",2,["edit","peek","release"]⟩
def src := {words(src)}
def dst := {words(dst)}
example := replay (src := src) (dst := dst) (u := u) (by decide +kernel)
'''
                for before, after in [('12', '13'), ('delete', 'other'), ('1', '0')]:
                    changed = dst.copy()
                    changed[changed.index(before)] = after
                    text += f'example : ¬ accepted src {words(changed)} u := by decide +kernel\n'
                # Mutate both ledgers consistently. The effects must still
                # meet the contract and the caller must discharge the owner.
                text += '''
def invalid (v : ThorClause.Unit) := !accepted (tokens v false) (tokens v true) v
example : invalid {u with calls := ["edit","release","peek"]} := by decide +kernel
example : invalid {u with calls := ["edit","peek","release","release"]} := by decide +kernel
example : invalid {u with size := 1} := by decide +kernel
example : invalid {u with variableName := "edit"} := by decide +kernel
example : invalid {u with variableName := "make"} := by decide +kernel
example : invalid {u with procs := u.procs ++ u.procs} := by decide +kernel
example : invalid {u with procs := u.procs.map (fun p =>
  if p.name == "edit" then {p with clause := .read} else p)} := by decide +kernel
example : invalid {u with procs := u.procs.map (fun p =>
  if p.name == "release" then {p with release := false} else p)} := by decide +kernel
'''
                script.write_text(text, encoding='utf-8')
                lean(str(script))
