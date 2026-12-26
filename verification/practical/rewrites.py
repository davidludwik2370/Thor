"""Step 5. Local equivalences on the checked Step 3 grammar only."""
from dataclasses import replace
from itertools import combinations
from . import checks as ch, programs as g, differential

RULES = ('rename','extract','defer','specialize','direct','last','implicit')
SEEDS = (11,18,39,42,43,49,52,55,56,63,73)
SPECIAL = 'through_int :: fn(xs: []int, f: Reader) -> int { return f(xs) }\n'


def rename(block, old, new):
    """All bindings in this grammar are distinct. Reject shadowing or capture."""
    names = [s.name for s in g.items(block) if s.name and s.op not in ('delete','defer')]
    ch.require(names.count(old)==1 and new not in names + ['flag','log'],'not a fresh binding')
    def ref(name):
        return new if name==old else name
    def expr(tree):
        if tree is None:
            return
        if tree.op=='ref':
            return g.var(ref(tree.tag))
        return replace(tree,args=tuple(map(expr,tree.args)))
    def visit(s):
        return replace(s,name=ref(s.name),body=tuple(map(visit,s.body)),expr=expr(s.expr))
    return tuple(map(visit,block))


def extract(block):
    """Extract whole int return operands exactly where and when they ran."""
    names = {s.name for s in g.items(block)}
    def transform(body):
        for s in body:
            if s.op=='return':
                ch.require(s.expr.op in ('call','switch','choice','array','fallback'),
                           'only a complete computed scalar return')
                fresh = 'before_return_'+str(len(names))
                ch.require(fresh not in names, 'temporary capture')
                names.add(fresh)
                yield g.Stmt('bind',fresh,s.expr)
                yield replace(s,expr=g.var(fresh))
            else:
                yield replace(s,body=tuple(transform(s.body)))
    return tuple(transform(block))


def rewrite(program, rules):
    ch.require(not program.fault and program==g.generate(program.seed),'unreviewed input')
    ch.require(len(set(rules))==len(rules) and set(rules)<=set(RULES),'unknown or repeated rewrite')
    p = program
    if 'rename' in rules:
        p = replace(p,producer=rename(p.producer,'source','read_only_view'),
                    consumer=rename(p.consumer,'view','outer_view'))
    if 'extract' in rules:
        p = replace(p,consumer=extract(p.consumer))
    if 'defer' in rules:
        start,*tail = p.consumer
        ch.require(start==g.Stmt('scoped','row') and
                   all(s.name!='row' for s in g.items(tail)),'expected unchanged scoped owner')
        p = replace(p,consumer=(g.Stmt('receive','row'),g.Stmt('defer','row'),*tail),cleanup='defer')
    # The remaining changes are surface alternatives for the same typed node.
    # Only replace the exact renderings of reviewed expression nodes in this tree.
    ch.require(g.outcomes(p)==g.outcomes(program),'structural rewrite changed observations')
    return p


def spell(p,rules):
    lines = [*g.emit_block(p,p.producer),'}',f'run_{p.seed} :: proc(log: ^Log, flag: bool) -> int {{',
             *g.emit_block(p,p.consumer)]
    original = '\n'.join(lines)
    if 'implicit' in rules:
        tail = p.producer[-1]
        ch.require(tail.op=='return' and tail.expr in (g.var('a'),g.var('b')),'expected a tail owner')
        i = len(list(g.emit_block(p,p.producer)))-1
        ch.require(lines[i]=='    return '+tail.expr.tag,'unexpected final statement')
        lines[i]='    '+tail.expr.tag
    changed = '\n'.join(lines)
    for rule,tag in [('specialize','generic'),('direct','callback'),('last','read')]:
        if rule not in rules:
            continue
        found = {}
        for s in g.items(p.producer+p.consumer):
            if not s.expr:
                continue
            for node in s.expr.walk():
                if node.op!=tag or (tag=='read' and node.tag!=-1):
                    continue
                arg, = node.args
                ch.require(arg.op=='ref' and arg.tag not in ('flag','base','local'),
                           'expected a stable nonempty row')
                name = arg.tag
                callee = 'first' if node.tag==0 else 'last'
                found[g.render_expr(node)] = {
                    'specialize':f'through_int({name}, {callee})',
                    'direct':f'{callee}({name})',
                    'last':f'{name}[len({name})-1]',
                }[rule]
        ch.require(found, 'missing site for '+rule)
        for old,new in found.items():
            ch.require(old in changed,'missing expression '+old)
            changed = changed.replace(old,new)
    return original,changed


def comparison(seeds,rules):
    originals = [g.generate(seed) for seed in seeds]
    programs = [rewrite(p,rules) for p in originals]
    text = g.source(programs)
    for p in programs:
        old,new = spell(p,rules)
        ch.require(text.count(old)==1,'ambiguous block')
        text = text.replace(old,new)
    if 'specialize' in rules:
        text += SPECIAL
    family = '+'.join(rules) or 'identity'
    return ch.Case('rewrite-'+family,family,text,tuple(x for p in originals for x in g.outcomes(p)))


def guard_cases():
    # Intentionally *inequivalent*. The numerical result alone would miss both.
    for label,expr,expected in [
        ('once','x := effect(&n)\n    result := x+x','6 1'),
        ('duplicate','result := effect(&n)+effect(&n)','6 2'),
        ('lazy','result := true ? 3 : effect(&n)','3 0'),
        ('hoist','x := effect(&n)\n    result := true ? 3 : x','3 1'),
    ]:
        text = '''package main
import "core:fmt"
effect :: proc(n: ^int) -> int { n^ += 1; return 3 }
main :: proc() {
    n := 0
    '''+expr+'''
    fmt.println(result,n)
}
'''
        yield ch.Case('guard-'+label,'guard-'+label,text,(expected,))


def variants(fast):
    yield ()
    if not fast:
        yield from ((rule,) for rule in RULES)
        yield from combinations(RULES,2)
    yield RULES


def plan(fast=False):
    profiles = ('checked',) if fast else ch.PROFILES
    for rules in variants(fast):
        case = comparison((11,) if fast else SEEDS,rules)
        yield from ch.jobs(case,['run'],profiles)
    for case in guard_cases():
        yield from ch.jobs(case,['run'],profiles)


if __name__=='__main__':
    differential.main(plan)
