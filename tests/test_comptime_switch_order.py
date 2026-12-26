"""Execution demand inside a selected arm still depends on inner control flow."""
import unittest

from tests import test_comptime_modes as modes
from tests import test_rust_compiler as native


class SwitchOrder(unittest.TestCase):
    setUpClass = classmethod(modes.ComptimeModeTests.setUpClass.__func__)
    setUp = modes.ComptimeModeTests.setUp
    write = modes.ComptimeModeTests.write
    call = modes.ComptimeModeTests.call

    prefix = '''package main
twice :: proc(n: int) -> int {
    if n == 0 { panic("zero selected") }
    return n*2
}
main :: proc() {
'''

    def test_selected_ancestors(self):
        self.write(self.prefix + '''
    a := #switch 1 {case 1: #switch 2 {case 3: #run twice(0); case: #run twice(9)}; case: #run twice(0)}
    b := #switch 1 {case 0: #run twice(0); case: #switch 4 {case 4: #run twice(8); case: #run twice(0)}}
    if a!=18 || b!=16 {panic("nested")}
}
''')
        for mode in modes.MODES:
            with self.subTest(mode=mode):
                self.call(mode=mode, cache=True)
                self.call(mode=mode, cache=True)

    def test_default_position(self):
        self.write(self.prefix + '''
    a := #switch 1 {case: #run twice(0); case 1: #run twice(11)}
    b := #switch 4 {case 1: #run twice(0); case: #run twice(0); case 4: #run twice(12)}
    c := #switch 6 {case: #run twice(13); case 2: #run twice(0)}
    if a!=22 || b!=24 || c!=26 {panic("fallback")}
}
''')
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.call(*flags)

    def test_selected_error(self):
        # An inactive fallback cannot hide an actual evaluation error.
        for e in ('#switch 2 {case: #run twice(1); case 2: #run twice(0)}',
                  '#switch 2 {case 2: #switch 3 {case 1: #run twice(4); case: #run twice(0)}; case: 5}'):
            self.write(self.prefix + '    x := ' + e + '\n    _ = x\n}\n')
            with self.subTest(expr=e):
                r, _ = self.call(command='check', status=1)
                self.assertIn('zero selected', r.stderr)

    def test_inner_lazy_expression(self):
        self.write(self.prefix + '''
    ok := #switch 2 {case 2: false && #run twice(0) == 3; case: true}
    v := #switch 1 {case 1: (#run twice(3) when true else #run twice(0)); case: 0}
    if ok || v!=6 {panic("nested condition")}
}
''')
        self.call()

    def test_runtime_switch(self):
        self.write(self.prefix + '''
    x := switch 4 {case: #run twice(0); case 4: #run twice(12)}
    if x!=24 {panic("wrong value")}
}
''')
        self.call()

    def test_statement_order(self):
        self.write(self.prefix + '''
    x := 0
    #switch {
    case: x = #run twice(0)
    case false: x = #run twice(0)
    case true:
        #switch 3 {
        case: x = #run twice(0)
        case 3: x = #run twice(6)
        }
    case #run twice(0) == 2: x = 7
    }
    #switch 4 {case 3: _ = #run twice(0)}
    if x != 12 {panic("wrong statement")}
}
''')
        self.call()

    def test_alternatives(self):
        self.write(self.prefix + '''
    a := #switch 4 {case: 0; case 4, #run twice(0): #run twice(7)}
    b := #switch 4 {case #run twice(1), #run twice(2), #run twice(0): 3; case: 0}
    c := #switch {case false, true, #run twice(0) == 1: 5; case: 0}
    d := #switch 4 {case 7, #run twice(3): 0; case: 8}
    e := #switch 3 {case < 6, #run twice(0): 9; case: 0}
    if a!=14 || b!=3 || c!=5 || d!=8 || e!=9 {panic("wrong alternative")}
}
''')
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                for _ in range(2):
                    self.call(*flags, cache=True)

    def test_required_alternative(self):
        self.write(self.prefix + '''
    x := #switch 4 {case 3, #run twice(0), 4: 1; case: 0}
    _ = x
}
''')
        r, _ = self.call(command='check', status=1)
        self.assertIn('zero selected', r.stderr)

    def test_known_argument_and_selector(self):
        # Readiness of the outer call and activity of the inner call must
        # make the same decision, including in the type witness.
        self.write(self.prefix + '''
    a := #run twice(#switch 4 {case: #run twice(0); case 4, #run twice(0): 7})
    b := #switch #run twice(2) {case 1..<6, #run twice(0): 14; case: 5}
    c := switch 4 {case: 0; case 4, #run twice(0): 14}
    if a!=14 || b!=14 || c!=14 {panic("nested demand")}
}
''')
        for mode in modes.MODES:
            with self.subTest(mode=mode):
                self.call(mode=mode, cache=True)
