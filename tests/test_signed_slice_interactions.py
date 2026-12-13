"""Compare normalization, order and evaluation count to an independent sequence model."""
import unittest

from tests import test_rust_compiler as base


class SignedSliceInteractions(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def test_all_valid_endpoints_and_omissions(self):
        lines = ['''package main
trace: int
mark :: proc(id, value: int) -> int { trace=10*trace+id; return value }
view :: proc(xs: []int) -> []int { trace=10*trace+1; return xs }
main :: proc() {
    xs := [8, 5, 7]
    when false { _=xs[-4:] }
''']
        bounds = [None, *range(-3, 4)]
        for lo in bounds:
            for hi in bounds:
                start, stop, _ = slice(lo, hi).indices(3)
                if start > stop:
                    continue
                a = '' if lo is None else f'mark(2, {lo})'
                b = '' if hi is None else f'mark(3, {hi})'
                expected = '1' + ('2' if a else '') + ('3' if b else '')
                lines += ['{ trace=0', f'v:=view(xs[:])[{a}:{b}]',
                          f'if trace!={expected} || len(v)!={stop-start} {{ panic("evaluation count or length") }}']
                if stop > start:
                    lines.append(f'if v[0]!=xs[{start}] || v[-1]!=xs[{stop-1}] {{ panic("endpoints") }}')
                lines.append('}')
        lines += ['if len(xs[-3:3])!=3 || len(xs[-1:2])!=0 { panic("static endpoints") }','}']
        self.source.write_text('\n'.join(lines))
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', 'run', flags)
                self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
