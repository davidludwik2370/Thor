"""Seeded, terminating Thor programs for the Step 3 coverage sample.

Only this bounded grammar is interpreted. Construction, validation and source
rendering are separate. A compiler result never determines which seeds are valid.
"""
from dataclasses import dataclass, replace
from hashlib import sha256
from itertools import count

from tests.test_evaluation_order import line

VERSION = 1
TRACE_LIMIT = 128
DEPTH = 4
ROUTES = (False, True)
FAULTS = ('missing-cleanup', 'released-read', 'released-result', 'wrong-type', 'out-of-scope')
CLEANUPS = ('explicit', 'defer', 'scoped')

# All generated calls refer to these monomorphic helpers, a specialization
# of through, or a generated earlier function. The call graph is acyclic.
CALL_HELPERS = """Reader :: fn([]int) -> int
first :: fn(xs: []int) -> int { xs[0] }
last :: fn(xs: []int) -> int { xs[-1] }
through :: fn(xs: []$T, f: fn([]T) -> int) -> int { f(xs) }
Combine :: fn(int, int) -> int
plus :: fn(a, b: int) -> int { a+b }
minus :: fn(a, b: int) -> int { a-b }
pick :: fn(test: bool) -> Combine { if test { return plus }; return minus }
"""
HEADER = """package main
import "core:fmt"
import "core:mem"

Log :: struct { sites: [128]int, n: int }
note :: proc(log: ^Log, site: int) {
    if log.n >= len(log.sites) { panic("trace overflow") }
    log.sites[log.n] = site
    log.n += 1
}
watch :: proc(log: ^Log, site, v: int) -> int { note(log, site); return v }
optional :: proc(v: int, ok: bool) -> (int, bool) { return v, ok }
""" + CALL_HELPERS + """fresh :: fn(x: int) -> []int {
    xs := make([]int, 3)
    xs[0] = x
    xs[1] = x+1
    xs[2] = x+2
    return xs
}
verify :: proc(run: proc(^Log, bool) -> int, flag: bool, folded: int) {
    tracker: mem.Tracking_Allocator
    mem.tracking_allocator_init(&tracker, context.allocator)
    defer mem.tracking_allocator_destroy(&tracker)
    log: Log
    observed: int
    {
        context.allocator = mem.tracking_allocator(&tracker)
        observed = run(&log, flag)
        if len(tracker.allocation_map) != 0 || len(tracker.bad_free_array) != 0 {
            panic("unbalanced allocation")
        }
    }
    fmt.print(folded, " ", observed, "|", sep="")
    for i in 0..<log.n { fmt.print(log.sites[i], ",", sep="") }
    fmt.println()
}
"""

# Signatures include all arguments, even operands a lazy operation can skip.
INT, BOOL, ROW = 'int', 'bool', '[]int'
OPS = {
    'watch': (INT, (INT,)), 'negate': (BOOL, (BOOL,)), 'less': (BOOL, (INT, INT)),
    'and': (BOOL, (BOOL, BOOL)), 'or': (BOOL, (BOOL, BOOL)),
    'choice': (INT, (BOOL, INT, INT)), 'fallback': (INT, (INT, BOOL, INT)),
    'switch': (INT, (INT, INT, INT)), 'array': (INT, (INT, INT, INT)),
    'call': (INT, (BOOL, INT, INT)), 'read': (INT, (ROW,)), 'tail': (ROW, (ROW,)),
    'generic': (INT, (ROW,)), 'callback': (INT, (ROW,)),
}


@dataclass(frozen=True)
class Expr:
    op: str
    args: tuple = ()
    tag: object = None

    def walk(self):
        yield self
        for child in self.args:
            yield from child.walk()


def var(name):
    return Expr('ref', tag=name)


def num(n):
    return Expr('int', tag=n)


@dataclass(frozen=True)
class Stmt:
    op: str
    name: str = ''
    expr: Expr = None
    body: tuple = ()


def items(block):
    for s in block:
        yield s
        yield from items(s.body)


@dataclass(frozen=True)
class Program:
    seed: int
    producer: tuple
    consumer: tuple
    cleanup: str
    fault: str = ''

    def features(self):
        tags = {self.cleanup}
        for s in items(self.producer + self.consumer):
            tags.add(s.op)
            if s.expr:
                tags.update(e.op for e in s.expr.walk())
        return sorted(tags)


class Choices:
    """Stable across interpreter versions. No global PRNG or unordered iteration."""
    def __init__(self, seed):
        if type(seed) is not int or not 0 <= seed < 2**32:
            raise ValueError('expected an unsigned 32-bit seed')
        self.seed = seed
        self.draws = count()
        self.sites = count(1)

    def pick(self, values):
        serial = f'thor/{VERSION}/{self.seed}/{next(self.draws)}'.encode('ascii')
        return values[int.from_bytes(sha256(serial).digest()[:8], 'big') % len(values)]

    def number(self):
        return num(self.pick(range(1, 20)))

    def read(self, row):
        return Expr(self.pick(('generic', 'callback', 'read')), (var(row),), self.pick((0, -1)))

    def observed(self, expr):
        return Expr('watch', (expr,), next(self.sites))

    def guard(self, scalars):
        test = Expr('less', (self.observed(var(self.pick(scalars))), self.number()))
        other = self.pick((var('flag'), Expr('negate', (var('flag'),))))
        return self.pick((test, Expr('and', (other,test)), Expr('or', (other,test))))

    def expression(self, depth, scalars, rows):
        """A binary fuel split limits both code size and worst-case trace length."""
        if not depth:
            source = self.pick((self.read(self.pick(rows)), var(self.pick(scalars)), self.number()))
            return self.observed(source)
        op = self.pick(('choice','fallback','call','switch','array'))
        left = self.expression(depth-1, scalars, rows)
        right = self.expression(self.pick(range(depth)), scalars, rows)
        if op == 'fallback':
            return Expr(op, (left, self.guard(scalars), right))
        if op == 'switch':
            return Expr(op, (self.observed(var(self.pick(scalars))), left, right))
        if op == 'array':
            # The index is itself evaluated after both elements.
            return Expr(op, (left, right, self.observed(num(self.pick((-1,-2))))))
        return Expr(op, (self.guard(scalars), left, right))

    def alias(self, name, original):
        expr = var(original)
        if self.pick((False, True)):
            expr = Expr('tail', (expr,))
        return Stmt('bind', name, expr)

    def later(self):
        return Stmt('note', expr=num(next(self.sites)))


def generate(seed):
    g = Choices(seed)
    first, second = g.pick((('a','b'), ('b','a')))
    def transfer(keep, release):
        return (Stmt(g.pick(('delete','defer')), release), Stmt('return', expr=var(keep)))

    # The second allocation depends on a borrow of the first. Each branch
    # must discharge the unreturned owner, regardless of the caller's route.
    producer = (Stmt('fresh','a',g.number()), g.alias('source','a'),
                Stmt('bind','observed',g.read('source')),
                Stmt('fresh','b',Expr('call',(var('flag'),var('observed'),g.number()))),
                Stmt('if',expr=var('flag'),body=transfer(first,second)), *transfer(second,first))
    cleanup = g.pick(CLEANUPS)
    start = (Stmt('scoped' if cleanup == 'scoped' else 'receive','row'), g.alias('view','row'),
             Stmt('immutable','base',g.read('view')))
    def finish(scalars, rows):
        result = g.expression(g.pick(range(1,DEPTH+1)),scalars,rows)
        if cleanup == 'explicit':
            return (Stmt('bind','answer',result), Stmt('delete','row'), Stmt('return',expr=var('answer')))
        return (Stmt('return',expr=result),)
    guard = g.pick((var('flag'),Expr('negate',(var('flag'),))))
    early = (g.later(), *finish(('base','local'), ('row','view','part')))
    nested = (g.later(), g.alias('part','view'), Stmt('bind','local',g.read('part')),
              Stmt('if',expr=guard,body=early), Stmt('observe',expr=g.observed(var('local'))))
    for _ in range(g.pick(range(3))):
        nested = (g.later(),Stmt('block',body=nested))
    cleanup_stmt = (Stmt('defer','row'),) if cleanup == 'defer' else ()
    consumer = (*start, *cleanup_stmt, g.later(), Stmt('block',body=nested),
                *finish(('base',),('row','view')))
    return Program(seed, producer, consumer, cleanup)


def invalidate(program, fault):
    """One contract violation in the producer. Never execute these cases."""
    if program.fault or fault not in FAULTS:
        raise ValueError('expected a positive case and one reviewed fault')
    a, alias, use, b, choose, *last = program.producer
    release, give = choose.body
    if fault == 'missing-cleanup':
        changed = (a, alias, use, b, replace(choose,body=(give,)), *last)
    elif fault == 'released-result':
        drop = Stmt('defer',give.expr.tag)
        changed = (a, alias, use, b, replace(choose,body=(release,drop,give)), *last)
    elif fault == 'released-read':
        changed = (a, alias, Stmt('delete','a'), use, b, Stmt('return',expr=var('b')))
    elif fault == 'wrong-type':
        changed = (replace(a,expr=var('flag')), alias, use, b, choose, *last)
    else:
        changed = (a, Stmt('block',body=(alias,)), use, b, choose, *last)
    return replace(program, producer=changed, fault=fault)


class Invalid(ValueError):
    """The generated tree is outside the positive grammar."""


def require(ok, kind):
    if not ok:
        raise Invalid(kind)


@dataclass(frozen=True)
class View:
    owner: str
    values: tuple
    whole: bool = True


def kind(value):
    return {bool:BOOL, int:INT, View:ROW}[type(value)]


class Execution:
    """A finite path through the two functions. Branches use only flag or !flag.
    Check skipped operands structurally, but log effects only if evaluated.
    """
    def __init__(self, flag, pure, received=None):
        self.names = {'flag':flag}
        self.pure = pure
        self.received = received
        self.live = set()
        self.trace = []
        self.cleanup = []

    def lookup(self, name):
        require(name in self.names, 'out-of-scope')
        value = self.names[name]
        if isinstance(value, View):
            require(value.owner in self.live, 'released-read')
        return value

    def check(self, tree):
        if tree.op == 'ref':
            require(not tree.args,'arity')
            return kind(self.lookup(tree.tag))
        if tree.op == INT:
            require(not tree.args and type(tree.tag) is int and -1000 <= tree.tag <= 1000, 'literal')
            return INT
        require(tree.op in OPS, 'unknown operation')
        out, params = OPS[tree.op]
        require(tuple(self.check(x) for x in tree.args) == params,'wrong-type')
        if tree.op in ('watch','fallback'):
            require(not self.pure,'effect in fn')
        if tree.op in ('read','generic','callback'):
            require(tree.tag in (0,-1),'index')
        if tree.op == 'array':
            index = tree.args[2]
            if index.op == 'watch':
                index = index.args[0]
            require(index in (num(-2),num(-1)),'index')
        return out

    def eval(self, tree):
        op, args, tag = tree.op, tree.args, tree.tag
        def arg(i):
            return self.eval(args[i])
        if op == INT:
            return tag
        if op == 'ref':
            return self.lookup(tag)
        if op == 'watch':
            v = arg(0)
            self.trace.append(tag)
            return v
        if op == 'less':
            return arg(0) < arg(1)
        if op == 'negate':
            return not arg(0)
        if op == 'and':
            return arg(0) and arg(1)
        if op == 'or':
            return arg(0) or arg(1)
        if op == 'choice':
            return arg(1) if arg(0) else arg(2)
        if op == 'switch':
            return arg(1) if arg(0) < 10 else arg(2)
        if op == 'fallback':
            value = arg(0)
            return value if arg(1) else arg(2)
        if op == 'call':
            plus, x, y = arg(0), arg(1), arg(2)
            return x+y if plus else x-y
        if op == 'array':
            return (arg(0),arg(1))[arg(2)]
        if op == 'tail':
            base = arg(0)
            require(len(base.values)>1,'empty view')
            return View(base.owner,base.values[1:],False)
        if op in ('read','callback','generic'):
            return arg(0).values[tag]
        raise Invalid('unhandled expression')

    def release(self, name):
        view = self.lookup(name)
        require(kind(view)==ROW and view.owner==name and view.whole,'release of borrow')
        self.live.remove(name)
        self.cleanup.append(name)

    def block(self, body):
        previous = self.names.copy()
        later = []
        result = None
        for s in body:
            if result is not None:
                break
            op = s.op
            if s.expr:
                self.check(s.expr)
                value = self.eval(s.expr)
            if op in ('bind','immutable','fresh','receive','scoped'):
                require(s.name not in self.names,'duplicate name')
                if op == 'fresh':
                    require(kind(value)==INT,'wrong-type')
                    value = View(s.name,(value,value+1,value+2))
                    self.live.add(s.name)
                if op in ('receive','scoped'):
                    require(self.received is not None,'missing transfer')
                    value = View(s.name, self.received.values)
                    self.received = None
                    self.live.add(s.name)
                    if op == 'scoped':
                        later.append(Stmt('delete',s.name))
                self.names[s.name] = value
            elif op == 'delete':
                self.release(s.name)
            elif op == 'defer':
                self.lookup(s.name)
                later.append(Stmt('delete',s.name))
            elif op == 'note':
                require(not self.pure and kind(value)==INT,'bad trace')
                later.append(s)
            elif op == 'block':
                result = self.block(s.body)
            elif op == 'if':
                require(s.expr in (var('flag'),Expr('negate',(var('flag'),))),'uncovered guard')
                if value:
                    result = self.block(s.body)
            elif op == 'return':
                require(kind(value)==(ROW if self.pure else INT),'wrong-type')
                if self.pure:
                    require(value.whole and s.expr==var(value.owner),'borrowed-result')
                result = value
            elif op != 'observe':
                raise Invalid('unknown statement')
        # Return operands have been captured. The returned owner must survive
        # every enclosing block's LIFO cleanup before transfer is complete.
        for action in reversed(later):
            if action.op == 'delete':
                self.release(action.name)
            else:
                self.trace.append(self.eval(action.expr))
        self.names = previous
        return result

    def run(self, body):
        result = self.block(body)
        require(result is not None,'missing return')
        if self.pure:
            require(result.owner in self.live,'released-result')
            self.live.remove(result.owner)
        require(not self.live,'missing-cleanup')
        require(self.received is None,'missing receive')
        require(len(self.trace)<=TRACE_LIMIT, 'trace overflow')
        return result


def outcomes(program):
    """Both entry values cover both control paths. No loop or recursion in a tree."""
    rows = []
    for flag in ROUTES:
        producer = Execution(flag,True)
        view = producer.run(program.producer)
        caller = Execution(flag,False,view)
        result = caller.run(program.consumer)
        folded = view.values[0]+view.values[-1]
        rows.append(f'{folded} '+line(result,caller.trace))
    return rows


def render_expr(e, *, direct=False):
    op, tag = e.op, e.tag
    if op in ('int','ref'):
        return str(tag)
    args = [render_expr(x, direct=direct) for x in e.args]
    a = args[0]
    if op == 'watch':
        return f'watch(log, {tag}, {a})'
    if op == 'negate':
        return f'(!{a})'
    if op == 'tail':
        return f'{a}[1:]'
    if op == 'read':
        return f'{a}[{tag}]'
    if op in ('generic','callback'):
        target = 'last' if tag else 'first'
        if direct:
            return f'{target}({a})'
        return f'through({a}, {target})' if op=='generic' else f'Reader({target})({a})'
    if op in ('less','and','or'):
        symbol = {'less':'<','and':'&&','or':'||'}[op]
        return f'({a} {symbol} {args[1]})'
    _,b,c = args
    if op == 'choice':
        return f'({a} ? {b} : {c})'
    if op == 'switch':
        return f'(switch {a} {{ case < 10: {b}; case: {c} }})'
    if op == 'call':
        if direct:
            return f'combine({a}, {b}, {c})'
        return f'pick({a})({b}, {c})'
    if op == 'array':
        return f'([{a}, {b}])[{c}]'
    if op == 'fallback':
        return f'(optional({a}, {b}) or_else {c})'
    raise Invalid('unknown expression')


def emit_block(program, body, indent='    ', *, direct=False):
    for s in body:
        op, name = s.op, s.name
        val = render_expr(s.expr, direct=direct) if s.expr else ''
        if op in ('if','block'):
            yield indent + (f'if {val} ' if op=='if' else '') + '{'
            yield from emit_block(program,s.body,indent+'    ',direct=direct)
            yield indent+'}'
        else:
            yield indent + {
                'bind':f'{name} := {val}', 'immutable':f'{name} :> {val}',
                'fresh':f'{name} := fresh({val})',
                'receive':f'{name} := give_{program.seed}(flag)',
                'scoped':f'{name} ~:= give_{program.seed}(flag)',
                'delete':f'delete({name})', 'defer':f'defer delete({name})',
                'note':f'defer note(log, {val})', 'observe':f'_ = {val}', 'return':f'return {val}'
            }[op]


def source(programs):
    programs = tuple(programs)
    require(programs and len({p.seed for p in programs})==len(programs),'ambiguous seed batch')
    require(not any(p.fault for p in programs) or len(programs)==1,'isolate each negative case')
    declarations, main = [HEADER], ['main :: proc() {']
    folds = []
    for p in programs:
        key = p.seed
        declarations += [f'give_{key} :: fn(flag: bool) -> []int {{', *emit_block(p,p.producer), '}',
                         f'run_{key} :: proc(log: ^Log, flag: bool) -> int {{', *emit_block(p,p.consumer), '}']
        if not p.fault:
            declarations += [f'fold_{key} :: fn(flag: bool) -> int {{',
                             f'    row ~:= give_{key}(flag)', '    return row[0]+row[-1]', '}']
            for flag in ('false','true'):
                main.append(f'    verify(run_{key}, {flag}, folded[{len(folds)}])')
                folds.append(f'    values[{len(folds)}] = fold_{key}({flag})')
    if folds:
        # One host invocation per batch. A standalone seed uses the same route.
        declarations += [f'fold_all :: fn() -> [{len(folds)}]int {{',
                         f'    values: [{len(folds)}]int', *folds,
                         '    return values','}', 'folded :: #run fold_all()']
    return '\n'.join(declarations+main+['}', ''])

