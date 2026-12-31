"""Independent Odin rendering of Step 3 trees.

No Thor source rendering, lowered code, or Python values enter this path.
Each expression becomes eager, sequenced statements or an explicit branch.
"""
from itertools import count

COMMON = '''package main
import "core:fmt"
import "core:mem"

Trace :: struct { data: [128]int, size: int }
record :: proc(t: ^Trace, id: int) {
    if t.size == len(t.data) { panic("too many events") }
    t.data[t.size] = id
    t.size += 1
}
make_three :: proc(first: int) -> []int {
    result := make([]int, 3)
    for i in 0..<3 { result[i] = first+i }
    return result
}
'''

PRELUDE = COMMON + '''observe :: proc(produce: proc(bool) -> []int, consume: proc(^Trace, bool) -> int, flag: bool) {
    tracker: mem.Tracking_Allocator
    mem.tracking_allocator_init(&tracker, context.allocator)
    defer mem.tracking_allocator_destroy(&tracker)
    t: Trace
    sum, answer: int
    {
        context.allocator = mem.tracking_allocator(&tracker)
        independent := produce(flag)
        sum = independent[0] + independent[len(independent)-1]
        delete(independent)
        answer = consume(&t, flag)
        if len(tracker.allocation_map) > 0 || len(tracker.bad_free_array) > 0 { panic("unexpected lifetime") }
    }
    fmt.printf("%d %d|", sum, answer)
    for event in t.data[:t.size] { fmt.printf("%d,", event) }
    fmt.println()
}
'''


class Reference:
    def __init__(self, seed):
        self.supply = count()
        self.seed = seed
        self.lines = []

    def emit(self, line):
        self.lines.append(line)

    def value(self, expr):
        op, args, tag = expr.op, expr.args, expr.tag
        if op == 'ref':
            return tag
        if op == 'int':
            return str(tag)
        dest = f'v{next(self.supply)}'
        a = self.value(args[0])
        out = self.emit
        if op in ('and','or'):
            out(f'{dest} := {a}')
            out(f'if {"" if op == "and" else "!"}{dest} {{')
            b = self.value(args[1])
            out(f'{dest} = {b}')
            out('}')
        elif op in ('switch','choice','fallback'):
            if op == 'fallback':
                cond = self.value(args[1])
            else:
                cond = a if op == 'choice' else f'{a} < 10'
            out(f'{dest}: int')
            out(f'if {cond} {{')
            left = a if op == 'fallback' else self.value(args[1])
            out(f'{dest} = {left}')
            out('} else {')
            right = self.value(args[2])
            out(f'{dest} = {right}')
            out('}')
        elif op == 'call':
            left = self.value(args[1])
            right = self.value(args[2])
            out(f'{dest} := {left}')
            out(f'if {a} {{ {dest} += {right} }} else {{ {dest} -= {right} }}')
        elif op == 'array':
            b = self.value(args[1])
            idx = self.value(args[2])
            out(f'{dest} := {a}')
            out(f'if {idx} == -1 {{ {dest} = {b} }}')
        elif op == 'watch':
            out(f'{dest} := {a}')
            out(f'record(t, {tag})')
        elif op == 'less':
            b = self.value(args[1])
            out(f'{dest} := {a} < {b}')
        elif op == 'negate':
            out(f'{dest} := !{a}')
        elif op == 'tail':
            out(f'{dest} := {a}[1:]')
        elif op in ('generic','callback','read'):
            idx = '0' if tag == 0 else f'len({a})-1'
            out(f'{dest} := {a}[{idx}]')
        else:
            raise ValueError(op)
        return dest

    def statements(self, body):
        for stmt in body:
            op, name = stmt.op, stmt.name
            v = self.value(stmt.expr) if stmt.expr else None
            if op in ('if','block'):
                self.emit('{' if op == 'block' else f'if {v} {{')
                self.statements(stmt.body)
                self.emit('}')
            elif op == 'fresh':
                self.emit(f'{name} := make_three({v})')
            elif op in ('bind','immutable'):
                self.emit(f'{name} := {v}')
            elif op in ('receive','scoped'):
                self.emit(f'{name} := produce_{self.seed}(flag)')
                if op == 'scoped':
                    self.emit(f'defer delete({name})')
            elif op == 'delete':
                self.emit(f'delete({name})')
            elif op == 'defer':
                self.emit(f'defer delete({name})')
            elif op == 'note':
                self.emit(f'defer record(t, {v})')
            elif op == 'return':
                self.emit(f'return {v}')
            elif op == 'observe':
                self.emit(f'_ = {v}')
            else:
                raise ValueError(op)


def source(programs):
    lines = [PRELUDE]
    main = ['main :: proc() {']
    for p in programs:
        if p.fault:
            raise ValueError('negative programs are compile-only')
        r = Reference(p.seed)
        r.emit(f'produce_{p.seed} :: proc(flag: bool) -> []int {{')
        r.statements(p.producer)
        r.emit('}')
        r.emit(f'consume_{p.seed} :: proc(t: ^Trace, flag: bool) -> int {{')
        r.statements(p.consumer)
        r.emit('}')
        lines.extend(r.lines)
        for flag in ('false','true'):
            main.append(f'observe(produce_{p.seed},consume_{p.seed},{flag})')
    return '\n'.join(lines + main + ['}', ''])

