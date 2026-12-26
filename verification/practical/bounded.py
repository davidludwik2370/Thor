"""Exhaust complete finite products of cleanup, views, callbacks and branch exits."""
from dataclasses import dataclass
from itertools import product
from . import checks as ch, differential

HEADER = """package main
import "core:fmt"
Reader :: fn([]int) -> int
first :: fn(v: []int) -> int { v[0] }
last :: fn(v: []int) -> int { v[-1] }
choose :: fn(flag: bool) -> Reader { if flag { return last }; return first }
forward :: fn(xs: []$T, f: fn([]T) -> int) -> int { f(xs) }
consume :: proc(xs: []int) -> int { result := xs[0]; delete(xs); return result }
"""
ROWS = {'a':(3,5), 'b':(7,11)}
ALLOCATE = ['a := make([]int,2); a[0]=3; a[1]=5', 'b := make([]int,2); b[0]=7; b[1]=11']
FLAGS = (True,False)
CALLS = {'direct':'first(view)', 'argument':'cb(view)', 'generic':'forward(view, cb)',
         'selected':'choose(flag)(view)'}
READ_ARMS = tuple(product(ROWS, (False,True), (False,True)))
DROPS = ('','a','b','later-a','later-b')
RETURN_ARMS = tuple(product(ROWS, DROPS))
MODES = ('early','joined')
BATCH = 20


@dataclass(frozen=True)
class Probe:
    text: tuple
    calls: tuple
    values: tuple
    # Line numbers here are one-based within the function.
    errors: tuple


def read_fixture(name, arms, mode, callback, cleanup):
    # Each path keeps one whole owner, reads a copied header or tail, and
    # releases both owners exactly once. The read may select the released one.
    lines = [f'{name} :: fn(flag: bool, cb: Reader) -> int {{', *ALLOCATE,
             'keep: []int', 'view: []int']
    calls, values, bad = [], [], set()

    def finish():
        if cleanup=='defer':
            lines.append('defer delete(keep)')
        lines.append('answer := '+CALLS[callback])
        site = len(lines)
        if cleanup=='explicit':
            lines.append('delete(keep)')
        lines.append('return answer')
        return site

    pending = False
    for flag,(owner,tail,other) in zip(FLAGS,arms):
        lines.append('if flag {' if flag else '} else {')
        drop = 'b' if owner=='a' else 'a'
        read = drop if other else owner
        lines.extend(['keep = '+owner, 'view = '+read+('[1:]' if tail else ''), f'delete({drop})'])
        # Independent concrete path. A view keeps the identity of its backing.
        live = set(ROWS)-{drop}
        invalid = read not in live
        if mode=='early':
            site = finish()
            if invalid:
                bad.add(site)
        else:
            pending |= invalid
        calls.append(f'{name}({str(flag).lower()},last)')
        index = int(tail or callback in ('generic','argument') or (callback=='selected' and flag))
        values.append(ROWS[read][index] if not invalid else None)
    lines.append('}')
    if mode=='joined':
        site = finish()
        if pending:
            bad.add(site)
    errors = tuple((site,'thor/fn-safety','released') for site in sorted(bad))
    return Probe(tuple(lines+['}']),tuple(calls),tuple(values),errors)


def transfer_fixture(name, arms, mode):
    # The owner chosen as result is independent of the cleanup choice.
    lines = [f'{name} :: fn(flag: bool) -> (out: []int) {{',*ALLOCATE]
    missing, expired, calls, values = set(), set(), [], []
    pending = False
    for flag,(owner,drop) in zip(FLAGS,arms):
        lines.extend(['if flag {' if flag else '} else {', 'out = '+owner])
        released = set()
        if drop:
            target = drop[-1]
            lines.append(('defer ' if drop.startswith('later-') else '')+f'delete({target})')
            released.add(target)
        if mode=='early':
            lines.append('return out')
            if owner in released:
                expired.add(len(lines))
        else:
            pending |= owner in released
        missing.update(set(ROWS)-released-{owner})
        calls.append(f'consume({name}({str(flag).lower()}))')
        values.append(ROWS[owner][0])
    lines.append('}')
    if mode=='joined':
        lines.append('return')
        if pending:
            expired.add(len(lines))
    errors = [(2+list(ROWS).index(o),'thor/fn-owner-cleanup',f"named allocation '{o}'")
              for o in sorted(missing)]
    errors += [(site,'thor/fn-safety','cannot return result') for site in sorted(expired)]
    return Probe(tuple(lines+['}']),tuple(calls),tuple(values),tuple(errors))


def products():
    for mode,callback,cleanup in product(MODES,CALLS,('explicit','defer')):
        key = f'read-{mode}-{callback}-{cleanup}'
        yield key,[read_fixture(f'read_{i}',arms,mode,callback,cleanup)
                   for i,arms in enumerate(product(READ_ARMS,repeat=2))]
    for mode in MODES:
        yield 'transfer-'+mode,[transfer_fixture(f'transfer_{i}',arms,mode)
                                for i,arms in enumerate(product(RETURN_ARMS,repeat=2))]


def assemble(name, family, probes):
    reject = bool(probes[0].errors)
    source,main,expected,errors = HEADER.splitlines(),[],[],[]
    for p in probes:
        ch.require(bool(p.errors)==reject,'mixed execution and rejection')
        errors.extend((len(source)+line,code,msg) for line,code,msg in p.errors)
        source.extend(p.text)
        if not reject:
            main.append('fmt.println('+', '.join(p.calls)+')')
            expected.append(' '.join(map(str,p.values)))
    text = '\n'.join([*source,'main :: proc() {',*main,'}', ''])
    locations = ch.Locations(tuple(errors),len(probes)) if reject else None
    return ch.Case(name,family,text,tuple(expected),locations)


def plan(fast=False):
    for family,probes in products():
        for reject in [False,True]:
            group = [p for p in probes if bool(p.errors)==reject]
            if fast:
                group = group[:1]+group[-1:]
            for start in range(0,len(group),BATCH):
                name = family+('-bad-' if reject else '-good-')+str(start)
                case = assemble(name,family,group[start:start+BATCH])
                yield from ch.jobs(case,['build' if reject else 'run'],
                                   ('checked',) if fast else ch.PROFILES)


if __name__=='__main__':
    differential.main(plan)
