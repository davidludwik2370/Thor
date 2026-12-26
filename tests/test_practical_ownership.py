"""Ownership proof dependencies, finite controls and ordinary compiler counterparts."""
from pathlib import Path
import json
import unittest

from tests import test_rust_compiler as native
from verification.practical import checks, ownership, ownership_grid


REPLACE = """package main
import "core:fmt"
Reader :: fn([]int) -> int
first :: fn(v: []int) -> int { v[0] }
invoke :: fn(v: []int, cb: Reader) -> int { cb(v[:]) }
sample :: fn(cb: Reader) -> int {
    a := make([]int, 3)
    b := make([]int, 3)
    a[1] = 7
    b[1] = 4
    rows := [1][]int{a}
    saved := rows[0]
    view := saved[1:]
    rows[0] = b
    value := invoke(view, cb)
    delete(saved)
    other := invoke(rows[0][1:], cb)
    delete(rows[0])
    return value*10 + other
}
main :: proc() { fmt.println(sample(first)) }
"""
CONTINUE = """package main
import "core:fmt"
Reader :: fn([]int) -> int
first :: fn(v: []int) -> int { v[0] }
choose :: fn(flag: bool, read: Reader) -> int {
    a := make([]int, 2)
    b := make([]int, 2)
    a[1] = 7
    b[1] = 4
    keep, view: []int
    for i in 0..<1 {
        if flag {
            keep = a
            view = a[1:]
            defer delete(b)
            continue
        } else {
            keep = b
            view = b[1:]
            defer delete(a)
            break
        }
    }
    defer delete(keep)
    return read(view)
}
main :: proc() { fmt.println(choose(true,first), choose(false,first)) }
"""
ACCESS = """package main
first :: fn(v: []int) -> int { v[0] }
main :: proc() {
    a := make([]int, 3)
    saved := a
    view := saved[1:]
    _ = first(view)
    delete(a)
}
"""


class ProofControls(unittest.TestCase):
    def test_complete_inventory(self):
        names = []
        for module in ownership.MODULES:
            text = (ownership.HERE/(module+'.lean')).read_text()
            names.extend(ownership.declarations(module, text))
        self.assertEqual(len(set(names)), len(names))
        self.assertEqual(set(names), set(ownership.recorded()['theorems']))
        self.assertIn('Practical.Own.Composition.callback_after_loop', names)
        self.assertIn('Practical.Own.Examples.no_fake', names)
        for edit in ('', 'theorem permits_live : True := by trivial'):
            with self.assertRaisesRegex(ValueError, 'inventory'):
                ownership.declarations('OwnJoin', 'namespace Practical.Own\n'+edit)

    def test_dependencies_fail_closed(self):
        clean = "'A' does not depend on any axioms\n'B' depends on axioms: [propext,\n Quot.sound]"
        names = ['A', 'B']
        self.assertEqual(ownership.dependencies(names, clean)['A'], [])
        for change in (clean.splitlines()[0], clean.replace("'B'", "'A'"),
                       clean.replace('propext', 'sorryAx'), clean.replace('Quot.sound', 'newTrust'),
                       clean+' extra', clean.replace('propext', 'Lean.ofReduceBool')):
            with self.assertRaises(ValueError):
                ownership.dependencies(names, change)

    def test_exact_finite_controls(self):
        samples = list(ownership_grid.expected())
        result = ownership_grid.compare(samples)
        self.assertEqual(result, dict(rows=2789, source_cases=1224))
        for i in (0,1089,1601,1665,1765,2788):
            wrong = samples.copy()
            wrong[i] = wrong[i][:-1] + ('0' if wrong[i][-1] == '1' else '1')
            with self.assertRaisesRegex(ValueError,'ownership row'):
                ownership_grid.compare(wrong)
        with self.assertRaisesRegex(ValueError,'missing'):
            ownership_grid.compare(samples[:-1])

    def test_lean_oracle_matches_concrete_paths(self):
        # This small executable panel needs no Phase 3 build. The full
        # ownership command rebuilds the source bridge and audits proofs.
        import os
        import shutil
        import subprocess
        import tempfile
        if not shutil.which('lean'):
            self.skipTest('Lean is required for the executable proof comparison')
        root = ownership.HERE
        with tempfile.TemporaryDirectory() as tmp:
            env = {**os.environ, 'LEAN_PATH': tmp}
            for module in ('OwnJoin','OwnBranches','OwnIteration','OwnEffects','OwnWitness'):
                subprocess.run(['lean','-DwarningAsError=true','-o',str(Path(tmp)/(module+'.olean')),
                                module+'.lean'],cwd=root,env=env,check=True,timeout=90)
            output = subprocess.check_output(['lean','-DwarningAsError=true','--run','OwnGrid.lean'],
                                             cwd=root,env=env,text=True,timeout=90)
        counts = ownership_grid.compare(output.splitlines())
        self.assertEqual(counts['rows'],2789)


class CompilerControls(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def check_case(self,name,source,command,**expected):
        case = checks.Case(name,'ownership-pilot',source,**expected)
        profiles = ('checked','no-assert','unchecked')
        for job in checks.jobs(case,[command],profiles):
            with self.subTest(label=job.label):
                seen = checks.observe(job)
                self.assertEqual(seen,dict.fromkeys(checks.HISTORIES,job.status))

    def test_displaced_owner_and_forwarded_callback(self):
        self.check_case('survivor',REPLACE,'run',lines=('74',))
        self.check_case('early',REPLACE.replace('value := invoke(view, cb)\n    delete(saved)',
                       'delete(saved)\n    value := invoke(view, cb)'),'build',
                       error=checks.Error(16,'released','thor/fn-safety',14))
        self.check_case('borrow',REPLACE.replace('delete(saved)','delete(view)'),'build',
                       error=checks.Error(16,'borrowed','thor/fn-safety',5))
        self.check_case('lost',REPLACE.replace('    delete(saved)\n',''),'build',
                       error=checks.Error(7,"named allocation 'a'",'thor/fn-owner-cleanup',5))

    def test_opposite_cleanup_on_continue_and_break(self):
        self.check_case('both',CONTINUE,'run',lines=('7 4',))
        for a,b in [('a','b'),('b','a')]:
            self.check_case('stale-'+a,CONTINUE.replace('view = '+a,'view = '+b),'build',
                            error=checks.Error(25,'released','thor/fn-safety',12))

    def test_actual_vet_trace_and_primary_site(self):
        code = ACCESS.replace('first(view)','view[0]')
        self.check_case('live',code,'vet',verdict='safe')
        bad = code.replace('_ = view[0]\n    delete(a)','delete(a)\n    _ = view[0]')
        self.check_case('expired',bad,'vet',verdict='unsafe',lifetime=8)

    def test_unknown_call_path_must_not_turn_into_a_safe_report(self):
        self.check_case('call',ACCESS,'vet',verdict='safe')
        self.source.write_text(ACCESS.replace('_ = first(view)\n    delete(a)',
                                               'delete(a)\n    _ = first(view)'))
        response = self.invoke('rust','vet',['--vet=lifetime,leak','--unverified','-json-errors'])
        report = json.loads(response.stderr)
        info = report['memory_safety']
        self.assertIn(info['verdict'], ('unsafe','undetermined'))
        if info['verdict']=='unsafe':
            self.assertEqual(response.returncode,3)
            self.assertEqual(info['trace'][-1]['pos']['line'],8)
        else:
            self.assertEqual(response.returncode,0)
            self.assertTrue(info['undetermined'])
        self.assertTrue(any(e.get('code')=='thor/lifetime' and e['pos']['line']==8 and
                            e.get('certainty')=='definite' for e in report['errors']))


if __name__ == '__main__':
    unittest.main()
