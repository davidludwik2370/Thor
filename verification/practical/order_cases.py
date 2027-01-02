"""Operand observations shared by the Lean and native checks.

The oracle uses ordinary integer arithmetic and explicit prefixes. It never
reads generated code, compiler diagnostics, or the machine's instruction list.
"""
from itertools import product

KINDS = ('open', 'closed', 'outside', 'outside_closed', 'in', 'not_in',
         'power', 'min_array', 'min_slice', 'max_array', 'max_slice', 'digits')
INPUTS = ((1,2,2,8), (2,2,1,0), (3,1,3,0), (2,3,2,9))
WRAPS = ('ternary','switch','fallback')


def outcome(kind, values, stop, enabled):
    x, y, z, new = values
    if not enabled:
        return (6,0,x,5678)
    if stop:
        return (77,stop,x if stop==1 else new, (518,5128,51238)[stop-1])
    if kind in KINDS[:4]:
        hit = x in range(y,z+int(kind in ('closed','outside_closed')))
        v = int(hit != kind.startswith('outside'))
    elif kind in ('in','not_in'):
        v = int((x in (y,z)) == (kind=='in'))
    elif kind == 'power':
        v = x ** (y ** z)
    elif kind == 'digits':
        v = 100*x+10*y+z
    else:
        reduce = min if kind.startswith('min') else max
        v = reduce(new if kind.endswith('slice') else x, y, z)
    return (v,0,new,512378)


def observations():
    for enabled,stop,values,kind in product((False,True),range(4),INPUTS,KINDS):
        yield outcome(kind,values,stop,enabled)


def expected_rows():
    for n, observation in enumerate(observations()):
        yield f"order {n} " + ' '.join(map(str,observation))


PRELUDE = '''package main
import "core:fmt"
State :: struct { slot: [3]int, log, fail, stopped, y, z, new: int }
mark :: proc(s: ^State, i, value: int) -> int {
    s.log = 10*s.log+i
    return value
}
take :: proc(s: ^State, i: int) -> (int,bool) {
    _ = mark(s,i,0)
    if i == 2 { s.slot[0] = s.new }
    if i == s.fail { s.stopped=i; return 0,false }
    if i == 1 { return s.slot[0],true }
    if i == 2 { return s.y,true }
    return s.z,true
}
fixed :: proc(n:int) -> [1]int { return [n] }
fill :: proc(slot:[]int,y,z:int) -> []int { slot[1]=y; slot[2]=z; return slot }
digits :: proc(a,b,c:int) -> int { return a*100+b*10+c }
select_default :: proc(s:^State, enabled:bool) -> (int,bool) {
    _ = mark(s,5,0)
    if enabled { return 0,false }
    return mark(s,6,6),true
}
'''


def operand(kind, terms):
    a,b,c = terms
    if kind in KINDS[:4]:
        op = 'not_in' if kind.startswith('outside') else 'in'
        dots = '..=' if kind in ('closed','outside_closed') else '..<'
        return f'int({a} {op} {b}{dots}{c})'
    if kind in ('in','not_in'):
        return f'int({a} {kind} [{b},{c}])'
    if kind == 'power':
        return f'({a} ** {b} ** {c})'
    if kind == 'digits':
        return f'digits({a},{b},{c})'
    op,style = kind.split('_')
    if style=='array':
        return f'{op}(**fixed({a}),{b},{c})'
    # Slice spreads come last. Evaluate the borrowed header before the
    # other two operands, then materialize the trailing two elements.
    seq = f'fill(s.slot[{a} - s.slot[0]:],{b},{c})'
    return f'({op}(..{seq}) or_else mark(s,9,99))'


def routine(kind, wrapper):
    expr = operand(kind,[f'(take(s,{i}) or_return)' for i in (1,2,3)])
    choose = {
        'ternary': f'mark(s,5,int(enabled)) == 1 ? {expr} : mark(s,6,6)',
        'switch': f'(switch mark(s,5,int(enabled)) {{ case 1: {expr}; case: mark(s,6,6) }})',
        'fallback': f'(select_default(s,enabled) or_else {expr})',
    }[wrapper]
    return f'''trial_{kind} :: proc(s:^State, enabled:bool) -> (result:int, done:bool) {{
    result = 77
    defer mark(s,8,0)
    witness: type_of(mark(s,9,0))
    _ = witness
    v := {choose}
    return mark(s,7,v),true
}}
'''


def source(wrapper, staged=False):
    # Index order matches observations. Each source body runs for every
    # stop, input and guard, with fresh state even after a failed call.
    trials = ''.join(routine(k,wrapper) for k in KINDS)
    calls = ''.join(f'''{{
  s := State{{slot=[x,0,0],y=y,z=z,new=new,fail=fail}}
  n,ok := trial_{k}(&s,enabled)
  if ok != (s.stopped==0) {{ panic("wrong status") }}
  rows[i] = [n,s.stopped,s.slot[0],s.log]
  i+=1
}}
''' for k in KINDS)
    rows = ','.join('['+','.join(map(str,values))+']' for values in INPUTS)
    size = 8*len(INPUTS)*len(KINDS)
    request = '#run ' if staged else ''
    return PRELUDE + trials + f'''
sample :: proc() -> [{size}][4]int {{
    rows: [{size}][4]int
    i:=0
    for enabled in [false,true] {{
        for fail in 0..<4 {{
            for args in [{rows}] {{
                x,y,z,new := **args
                {calls}
            }}
        }}
    }}
    return rows
}}
main :: proc() {{
    rows := {request}sample()
    for row in rows {{ fmt.println(row[0],row[1],row[2],row[3]) }}
}}
'''
