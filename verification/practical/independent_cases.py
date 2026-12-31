"""Small, reviewed source obligations for both independent project readers."""
from dataclasses import dataclass, field
from textwrap import dedent

AREAS = ('aggregate', 'collection', 'generic', 'control', 'cleanup', 'import', 'interface')


@dataclass(frozen=True)
class Case:
    name: str
    areas: str
    rules: str
    families: str
    roles: str
    body: str
    declarations: str = ''
    providers: dict[str, str] = field(default_factory=dict)
    external: str = ''
    # Each change must fit exactly once in the real output of the accepted case.
    changes: tuple[tuple[str, str, str], ...] = ()
    outside: str = ''

    def sources(self):
        body = dedent(self.body).strip().replace('\n', '\n    ')
        main = f'package main\n{self.declarations}main :: proc() {{\n    {body}\n}}\n'
        return {'main.thor': main, **self.providers}


PAIR = 'Pair :: struct { a,b:int }\n'
FIRST = 'first :: proc(xs:[]$T) -> T { return xs[0] }\n'
TAKE = 'package ops\ntake :: proc(x:$T) -> T { return x }\n'
KEEP = 'package ops\nkeep :: proc(x:int) -> int { return x }\n'

# Rules describe only the aspect exercised by the fixture. For instance,
# verifying one array initializer does not establish all of expr-array.
CASES = (
    Case('named-fields', 'aggregate', 'binding-immutable', 'aggregate-literal permissions',
         'immutable', 'p :> Pair{b=4, a=2}\n_ = p.b', PAIR,
         changes=(('swap-fields', 'b=4, a=2', 'a=4, b=2'),)),
    Case('named-return', 'aggregate control', 'eval-exit names-scope', 'aggregate-literal named-results',
         'named-return', 'a,b := get()\n_ = a.x+b',
         'P :: struct { x:int }\nget :: proc() -> (p:P, n:int) {p=P{3}; n=2; return}\n',
         changes=(('change-result', 'p=P{3}', 'p=P{2}'),)),
    Case('generic-record', 'aggregate generic', 'names-scope', 'aggregate-literal resolution',
         'declaration', 'p := Pair(int){1, 2}\n_ = p.a', 'Pair :: struct($T: typeid) { a,b:T }\n',
         changes=(('change-type', 'Pair(int)', 'Pair(uint)'),)),
    Case('inferred-count', 'collection', 'names-scope', 'aggregate-literal iteration',
         'loop', 'items := [?]int{1,2,3}\nfor x, i in items { _ = x + i }',
         changes=(('drop-element', '{1,2,3}', '{1,2}'),)),
    Case('map-iteration', 'collection control cleanup', 'eval-defer eval-exit names-scope',
         'iteration deferred-block', 'register loop condition', """
         m := make(map[string]int)
         defer { delete(m) }
         m["left"] = 42
         for k,v in m { if v < 1 do continue; _ = k }
         """, changes=(('swap-map-binders', 'for k,v', 'for v,k'),
                       ('eager-cleanup', 'defer { delete(m) }', 'delete(m)'))),
    Case('identity', 'generic', 'fn-specialize fn-tail', 'generic-scalar promotion',
         'instance-guard scalar-identity generic-library', 'x := 1\ny := identity(x)\n_ = y',
         'identity :: fn(x: $T) -> T { x }\n',
         changes=(('wrong-operand', '_result_0=x;return', '_result_0=x*x;return'),
                  ('change-instance', '((T==int))', '((T==uint))'))),
    Case('square', 'generic', 'fn-specialize fn-tail', 'generic-scalar promotion',
         'scalar-square aggregate-library', 'x := 1\ny := square(x)\n_ = y',
         'square :: fn(x: $T) -> T { x*x }\n'),
    Case('slice-call', 'generic collection', 'expr-array index-view names-scope', 'array resolution',
         'infer-array', 'a := [1,2,3]\nb := a[1:]\nn := first(b)\n_ = n', FIRST,
         changes=(('wrong-index', 'return xs[0]', 'return xs[1]'),)),
    Case('fixed-call', 'generic collection', 'names-scope', 'resolution aggregate-literal',
         'procedure', 'xs := [2]int{5,6}\n_ = head(xs)',
         'head :: proc(xs:[2]$T) -> T { return xs[0] }\n'),
    Case('chain', 'control', 'eval-choice eval-exit', 'else-if', 'else-if condition', """
         x := 3
         if x == 0 {return} else if x == 1 {return} else if x == 2 {return} else { _ = x }
         """, changes=(('drop-else', 'else if x == 1', 'if x == 1'),)),
    Case('explicit-block', 'control', 'eval-choice eval-exit', '', 'else condition',
         'x := 2\nif x < 1 {return} else {if x > 3 {return}}'),
    Case('counted', 'control', 'eval-choice eval-exit', 'counted-loop', 'loop condition',
         'n := 4\nfor i := 0; i < n; i += 1 { if i == 2 do continue }',
         changes=(('change-step', 'i += 1', 'i += 2'),)),
    Case('two-owners', 'cleanup control', 'scope-owner eval-defer eval-exit binding-immutable',
         'scoped permissions deferred-block', 'capture-allocator owner release-final-slot register', """
         xs ~:> make([]int,2)
         ys ~:= make([]int,3)
         defer { _ = len(ys) }
         if len(xs) > 1 { return }
         """, changes=(('wrong-slot', 'cleanup(&ys,', 'cleanup(&xs,'),
                       ('drop-defer', 'defer { _ = len(ys) }', '{ _ = len(ys) }'))),
    Case('generic-cleanup', 'generic cleanup collection control',
         'scope-owner eval-exit binding-immutable', 'resolution scoped permissions',
         'owner release-final-slot', 'xs ~:> make([]int,3)\nn := first(xs)\nif n == 0 { return }', FIRST),
    Case('local-selection', 'import generic', 'names-import names-scope',
         'selection local-selection resolution', 'qualify-import validate-import',
         'a := 4\nb := take(a)\nc := ops.keep(b)\n_ = c', 'import "ops" / take\n',
         {'ops/left.thor': TAKE, 'ops/right.thor': KEEP},
         changes=(('change-provider', '.take(a)', '.keep(a)'),)),
    Case('clock', 'interface import', 'names-import eval-order', 'selection package',
         'qualify-import validate-import', 'start := now()\nelapsed := since(start)\nsecs := duration_seconds(elapsed)\n_ = secs',
         'import _ "core:time" / now, since, duration_seconds\n',
         external='core:time::now core:time::since core:time::duration_seconds',
         changes=(('extra-read', '.since(start)', '.since(now())'),)),
    Case('combined', ' '.join(AREAS), 'binding-immutable scope-owner eval-choice eval-exit names-import names-scope',
         'aggregate-literal iteration permissions resolution scoped else-if local-selection selection',
         'immutable loop else-if release-final-slot qualify-import validate-import', """
         items :> [?]Pair{{1,2},{3,4}}
         for p, i in items {
             xs ~:> make([]int, 3)
             n := take(p.a)
             if n < 0 {continue} else if i < 5 { println(n) }
             _ = len(xs)
         }
         """, 'import _ "ops" / take\nimport "core:fmt" / println\n' + PAIR,
         {'ops/util.thor': TAKE}, 'core:fmt::println',
         (('wrong-field', '.take(p.a)', '.take(p.b)'),)),
    Case('symbolic-length', 'generic collection', 'names-scope', 'symbolic-length resolution', 'procedure',
         'a := [2]int{1,2}\n_ = head(a)', 'head :: proc(xs: [$N]$T) -> T {return xs[0]}\n',
         changes=(('freeze-extent', '[$N]$T', '[2]$T'),)),
    Case('shared-length', 'generic collection', 'names-scope', 'symbolic-length resolution', 'procedure',
         'a := [2]int{1,2}\nb := [2]int{3,4}\nx := last(a,b)\n_ = x[0]',
         'last :: proc(a: [$N]$T, b: [N]T) -> [N]T {return b}\n',
         changes=(('return-other-array', 'return b', 'return a'), ('freeze-result', '-> [N]T', '-> [2]T'))),
    Case('distinct-instances', 'generic collection', 'names-scope', 'symbolic-length resolution', 'procedure',
         'a := [2]int{1,2}\nb := [3]bool{true,false,true}\n_ = head(a)\n_ = head(b)',
         'head :: proc(xs: [$N]$T) -> T {return xs[0]}\n',
         changes=(('reuse-first-instance', 'head(b)', 'head(a)'),)),
    Case('computed-guard', 'control collection', 'index-sequence eval-choice',
         'counted-loop indexed-guard read-path', 'path-helper condition',
         'a := [1,2,3]\nfor i := 0; i < len(a); i += 1 { if a[i] == 2 do continue }',
         changes=(('change-predicate', '== 2 do continue', '!= 2 do continue'),
                  ('unchecked-index', 'checked=true', 'checked=false'))),
    Case('short-circuit', 'control collection', 'index-sequence eval-choice eval-order',
         'indexed-guard short-circuit index-call read-path', 'path-helper condition',
         'a := [1,2]\ni := 3\nif i >= len(a) || a[pick()] > 0 do return',
         'pick :: proc() -> int {return 0}\n',
         changes=(('force-read', ' || ', ' && '), ('repeat-call', ':= pick()', ':= pick()+pick()'))),
    Case('loop-test', 'control collection', 'index-sequence eval-choice eval-order eval-exit',
         'counted-loop short-circuit indexed-guard read-path', 'loop-test path-helper',
         'a := [1,2,3]\nfor i:=0; i<3 && a[i]>0; i+=1 {continue}',
         changes=(('eager-loop-test', ' && ', ' || '),)),
    Case('nested-field', 'aggregate collection control', 'index-sequence eval-choice eval-order',
         'nested-read read-field indexed-guard read-path', 'path-helper condition',
         'a := [2][1]Cell{{{1}},{{2}}}\ni,j := 1,0\nif a[i][j].n == 2 do return',
         'Cell :: struct { n:int }\n',
         changes=(('swap-indices', '&(a), &(i), &(j)', '&(a), &(j), &(i)'),
                  ('change-field', '.n == 2', '.other == 2'))),
    Case('switch-index', 'collection control', 'index-sequence eval-choice',
         'read-path', 'statement-switch path-helper',
         'a := [1,2]\ni := -1\nswitch a[i] {case < 2: hit(); case: miss()}',
         'hit :: proc() {}\nmiss :: proc() {}\n',
         changes=(('change-switch-index', 'i := -1', 'i := 0'),)),
    Case('offset-flag', 'collection control', 'index-sequence eval-choice',
         'indexed-guard read-path', 'path-helper condition',
         'a := [2]bool{false,true}\ni := 1\nif !a[i-1] do return',
         changes=(('reverse-offset', ')-1', ')+1'), ('lose-negation', 'if !', 'if '))),
    # Valid programs outside the reviewed expression grammar on both paths.
    Case('extent-expression', 'generic collection', 'names-scope', '', '',
         'a := [2]int{1,2}\n_ = grow(a)',
         'grow :: proc(a: [$N]$T) -> [N+1]T {b: [N+1]T; return b}\n',
         outside="unmodeled operator '['"),
    Case('sum-index', 'control collection', 'index-sequence eval-choice', '', '',
         'a := [1,2,3]\ni,j := 0,1\nif a[i+j] == 2 do return',
         outside='expected a typed signed read path'),
)
