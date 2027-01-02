"""Mixed early exits. The oracle uses source control flow, never helper tags."""
from itertools import product

ACTIONS = ('or_return', 'or_break', 'or_continue')
TRIPLES = tuple(product(ACTIONS, repeat=3))


def observations():
    # The loop has one working iteration and a sentinel iteration. A transfer
    # to the next iteration visits the sentinel, a break skips it, and only
    # a return skips the operation after the loop.
    for enabled in (False, True):
        for failure in range(4):
            for sites in TRIPLES:
                location = failure if enabled else 0
                action = sites[location-1] if location else None
                # Each successful operand contributes its digit, as does
                # the failing operand. A disabled arm visits none of them.
                events = '123'[:location or 3] if enabled else ''
                value = 77
                ok = 1
                if not location:
                    value = 1 if enabled else 6    # 2 in 1..<3
                    events += '4'
                events += '8'        # loop defer
                if action == 'or_continue':
                    events += '5'
                if action == 'or_return':
                    ok = 0
                else:
                    events += '7'
                events += '9'        # procedure defer
                yield int(events), value, ok, location


def expected_rows():
    for i, row in enumerate(observations()):
        yield f'mixed {i} ' + ' '.join(map(str, row))


def source(staged=False, nested=True):
    decls = ['''package main
import "core:fmt"
State :: struct { log, fail, site: int }
mark :: proc(s:^State, n:int) { s.log = s.log*10+n }
take :: proc(s:^State, n:int) -> (int, bool) {
    mark(s,n)
    if n == s.fail { s.site=n; return -1,false }
    return n == 1 ? 2 : n == 2 ? 1 : 3, true
}
''']
    calls = []
    for i, actions in enumerate(TRIPLES):
        a, b, c = (f'(take(s,{n}) {op})' for n, op in enumerate(actions, 1))
        expr = f'int({a} in {b}..<{c})'
        if nested:
            expr = 'switch enabled { case true: ' + expr + '; case: 6 }'
        else:
            expr = 'enabled ? ' + expr + ' : 6'
        decls.append(f'''trial_{i} :: proc(s:^State, enabled:bool) -> (value:int, ok:bool) {{
    value = 77
    defer mark(s,9)
    for turn in 0..<2 {{
        if turn == 1 {{ mark(s,5); break }}
        defer mark(s,8)
        value = {expr}
        mark(s,4)
        break
    }}
    mark(s,7)
    return value,true
}}
''')
        calls.append(f'''            {{
                s := State{{fail=failure}}
                v, ok := trial_{i}(&s, enabled)
                rows[j] = [s.log, v, int(ok), s.site]
                j += 1
            }}''')
    return ''.join(decls) + '''sample :: proc() -> [216][4]int {
    rows: [216][4]int
    j := 0
    for enabled in [false,true] {
        for failure in 0..<4 {
''' + '\n'.join(calls) + '''
        }
    }
    return rows
}
main :: proc() {
    rows := ''' + ('#run ' if staged else '') + '''sample()
    for r in rows { fmt.println(r[0],r[1],r[2],r[3]) }
}
'''
