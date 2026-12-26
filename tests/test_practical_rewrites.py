"""Step 5 checks for equivalence assumptions, actual transformations and contrast cases."""
from dataclasses import replace
import unittest

from tests import test_rust_compiler as native
from verification.practical import rewrites as rw, programs as g, checks as ch


class RewriteTests(unittest.TestCase):
    def test_every_candidate_is_applicable_and_changes_source(self):
        original = g.source(map(g.generate,rw.SEEDS))
        base = rw.comparison(rw.SEEDS,())
        self.assertEqual(base.source,original)
        seen = set()
        for rules in rw.variants(False):
            variant = rw.comparison(rw.SEEDS,rules)
            self.assertEqual(base.lines,variant.lines,rules)
            self.assertNotIn(variant.source,seen,rules)
            seen.add(variant.source)
        self.assertEqual(len(seen),30)
        self.assertEqual(len(base.lines),22)

    def test_intended_nodes_change(self):
        case = rw.comparison((11,),rw.RULES)
        code = case.source
        self.assertIn('read_only_view :=',code)
        self.assertIn('outer_view :=',code)
        self.assertIn('before_return_',code)
        self.assertIn('row := give_11(flag)\n    defer delete(row)',code)
        self.assertIn('through_int(row,',code)
        self.assertNotIn('Reader(last)(',code)
        self.assertNotIn('Reader(first)(',code)
        self.assertIn('[len(',code)
        tail = g.generate(11).producer[-1].expr.tag
        self.assertIn(f'    {tail}\n}}\nrun_11',code)

    def test_side_conditions(self):
        p = g.generate(11)
        for bad in [('defer','defer'),('unknown',)]:
            with self.assertRaisesRegex(ValueError,'unknown or repeated'):
                rw.rewrite(p,bad)
        for name in ('flag','log','row','part','answer_not_present'):
            if name=='answer_not_present':
                body=rw.rename(p.consumer,'view',name)
                self.assertNotEqual(body,p.consumer)
            else:
                with self.assertRaisesRegex(ValueError,'fresh'):
                    rw.rename(p.consumer,'view',name)
        with self.assertRaisesRegex(ValueError,'unchanged scoped owner'):
            rw.comparison((0,),('defer',))
        with self.assertRaisesRegex(ValueError,'complete computed scalar'):
            rw.comparison((0,),('extract',))
        with self.assertRaisesRegex(ValueError,'missing site'):
            rw.comparison((0,),('specialize',))
        with self.assertRaisesRegex(ValueError,'unreviewed input'):
            rw.rewrite(g.invalidate(p,'released-result'),('defer',))
        with self.assertRaisesRegex(ValueError,'unreviewed input'):
            rw.rewrite(replace(p,consumer=p.consumer[1:]),('direct',))

    def test_effectful_index_base_is_rejected(self):
        p = g.generate(11)
        expr = g.Expr('read',(g.Expr('tail',(g.var('row'),)),),-1)
        altered = replace(p,consumer=(*p.consumer,g.Stmt('observe',expr=expr)))
        with self.assertRaisesRegex(ValueError,'stable nonempty'):
            rw.spell(altered,('last',))

    def test_inequivalent_controls_keep_the_value_but_change_call_count(self):
        once,duplicate,lazy,eager = rw.guard_cases()
        for left,right in [(once,duplicate),(lazy,eager)]:
            self.assertEqual(left.lines[0].split()[0],right.lines[0].split()[0])
            with self.assertRaisesRegex(ValueError,'row 0'):
                ch.check_output(right.lines[0]+'\n',left.lines)


class NativeEquivalence(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def test_single_and_combined_rewrites_preserve_both_routes(self):
        for rules,profile in [((),'checked'),(rw.RULES,'checked'),(('specialize','direct'),'no-assert'),
                              (rw.RULES,'unchecked')]:
            case = rw.comparison((11,43,73),rules)
            result = ch.observe(ch.Job(case,'run',profile,'normal'))
            self.assertEqual(result,dict(cold='matched',warm='matched'),rules)

    def test_negative_controls_are_observable_in_release(self):
        for case in rw.guard_cases():
            result = ch.observe(ch.Job(case,'run','unchecked','normal'))
            self.assertEqual(result,dict(cold='matched',warm='matched'),case.name)

