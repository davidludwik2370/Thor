"""Release expectations for the frozen 4.1 indexing survey.

Only the original inputs and before-counts come from the ledger. The expected
translations, stops and deliberately wrong edits below are reviewed separately.
"""
import hashlib
import json
from pathlib import Path

from .independent_cases import CASES as CORE, Case


def baseline():
    # Normalize the line endings of the checkout, never those inside a JSON string.
    text = Path(__file__).with_name('indexing-audit.jsonl').read_text(encoding='utf8')
    if hashlib.sha256(text.encode()).hexdigest() != 'f4cd34eee67921b44d41adb0ecad1bc37ef695d11e5891d8e937b3ab9be994c5':
        raise ValueError('the dated 4.1 baseline changed')
    return {row['name']: row for row in map(json.loads, text.splitlines())}


SURVEY = baseline()
REUSED = {
    'i+j': 'sum-index', 'i*2-1': 'index-product', 'discard i+j': 'index-discard',
    'write i+j': 'mix-place', 'compound i': 'mix-compound', 'local 1+2': 'extent-literal',
    'local N+1': 'extent-constant', 'result N+1': 'extent-expression',
    'body i': 'generic-body-read', 'constant subscript': 'index-constant',
}


def fixture(name):
    return REUSED.get(name, 'audit-' + name.replace(' ', '-'))


def case(name, families, roles, *changes, areas='collection', rules='index-sequence', **evidence):
    declarations, body = SURVEY[name]['source'].removeprefix('package main\n').split('main :: proc() {\n')
    return Case(fixture(name), areas, rules, families, roles, body.removesuffix('}\n'),
                declarations, changes=changes, **evidence)


OFFSET = ('shift-index', '_bound_0 := (', '_bound_0 := 1+(')
SUM = ('wrong-operation', '^)+(', '^)-(')
SWAP = ('swap-captures', '&(i), &(j)', '&(j), &(i)')
SWITCH = 'the verifier needs a comparison or half-open range here, ordinary switch values are not yet modeled'


def guard(name, *changes, families='array index-arithmetic', roles='path-helper', schedule=(),
          rules='', areas='control collection'):
    return case(name, (families + ' indexed-guard read-path').strip(), ('condition ' + roles).strip(),
                *changes, areas=areas, rules=('index-sequence eval-choice ' + rules).strip(), schedule=schedule)


def call(name, change, twice=False):
    count = 2 if twice else 1
    arithmetic = ' index-arithmetic' if '+' in name else ''
    return guard(name, change, families='array index-call' + arithmetic, rules='eval-order',
                 schedule=('if/pick()',) * count + ('if/[]',))


def result(expr, size):
    # Equal numerical lengths still have distinct symbolic syntax and binding sites.
    families = 'symbolic-length resolution' + ('' if expr == 'N' else ' computed-length')
    return case('result ' + expr, families, 'meta',
                ('freeze-result', f'-> [{expr}]T', f'-> [{size}]T'),
                ('change-local', f'b: [{expr}]T', f'b: [{expr}+1]T'),
                areas='generic collection', rules='names-scope', lengths=((2, size, size),))


EXTRA = (
    # Direct inherited access, folded access and calculated reads are distinct.
    case('1', 'array', 'infer-array condition', ('change-slot', 'a[1]', 'a[0]'),
         areas='control collection', rules='expr-array eval-choice'),
    guard('-1', ('wrong-fold', '(a)[2]', '(a)[1]'), roles='infer-array'),
    guard('1+1', ('wrong-sum', 'a[1+1]', 'a[1+0]'), roles='infer-array'),
    guard('i', OFFSET, families='array'),
    guard('-i', ('drop-sign', ':= -(', ':= (')),
    guard('i+1', ('wrong-sign', '^)+1', '^)-1')),
    guard('i-1', ('wrong-sign', '^)-1', '^)+1')),
    guard('-i+1', ('drop-sign', ':= -(', ':= (')),
    guard('(i)', ('negate-group', ':= ((', ':= -((')),
    guard('1+i', ('change-left', ':= 1+(', ':= 0+(')),
    guard('i+0+1', ('drop-suffix', '^)+0+1', '^)+0')),
    guard('i+i', SUM),
    guard('i-j', ('reverse-sign', '^)-(', '^)+('), SWAP),
    guard('i*2', ('change-factor', '^)*2', '^)*1')),
    guard('i+(j-1)', ('change-inner-sign', '^)-1)', '^)+1)')),
    guard('i+j*2', ('drop-product', 'capture_2^)*2', 'capture_2^)'), SWAP),
    guard('a[i]', OFFSET, families='array nested-bound', rules='eval-order'),
    call('pick()', ('drop-call', ':= pick()', ':= 0')),
    call('pick()+i', ('repeat-call', ':= pick()+(', ':= pick()+pick()+(')),
    call('i+pick()', ('drop-call', '^)+pick()', '^)')),
    call('pick()+pick()', ('merge-calls', 'pick()+pick()', 'pick()'), twice=True),
    call('pick(i)', ('change-argument', 'pick((', 'pick(1+(')),
    case('read i', 'array read-path', 'path-helper value-read', OFFSET),
    case('read i+j', 'array read-path index-arithmetic', 'path-helper value-read', SUM),
    case('discard i', 'array read-path', 'path-helper value-read', OFFSET),
    case('write i', 'array fixed-access', 'cell-helper cell-store', OFFSET,
         ('wrong-value', ')^ = 9', ')^ = 8'), rules='index-sequence emit-assignment'),
    case('compound i+j', 'array index-arithmetic indexed-write read-path', 'indexed-write path-helper',
         ('lose-update', ')^ += 1', ')^ = 1'), SUM, rules='index-sequence emit-assignment'),
    case('slice i', 'array indexed-slice', 'indexed-slice path-helper', OFFSET, rules='index-view'),
    case('slice i+j', 'array index-arithmetic indexed-slice', 'indexed-slice path-helper', SUM,
         ('close-end', 'checked=true):]', 'checked=true):2]'), rules='index-view'),
    guard('lazy i', ('invert-guard', ' && ', ' || '), families='array short-circuit', rules='eval-order'),
    guard('lazy i+j', ('invert-guard', ' && ', ' || '), SUM, families='array short-circuit index-arithmetic',
          rules='eval-order'),
    case('switch i', '', '', areas='control collection', rules='index-sequence eval-choice switch-compare',
         outside='main.thor(5:23) ' + SWITCH),
    case('switch i+j', '', '', areas='control collection', rules='index-sequence eval-choice switch-compare',
         outside='main.thor(5:25) ' + SWITCH),
    guard('nested i', OFFSET, families='aggregate-literal nested-read', areas='aggregate collection control'),
    guard('nested i+j', SUM, ('lose-step', ')[0] ==', ') =='), families='aggregate-literal nested-read index-arithmetic',
          areas='aggregate collection control'),
    guard('slice guard i', OFFSET, families=''),
    guard('slice guard i+j', SUM, families='index-arithmetic'),
    guard('immutable index', OFFSET, families='array permissions', roles='immutable path-helper',
          rules='binding-immutable'),
    guard('immutable pair', SWAP, families='array permissions index-arithmetic', roles='immutable path-helper',
          rules='binding-immutable'),
    guard('field', ('change-field', 'capture_1^).n', 'capture_1^).m'), families='array aggregate-literal resolution',
          areas='aggregate collection control'),
    case('unsigned', '', '', areas='control collection', rules='index-sequence eval-choice switch-compare',
         outside='main.thor(5:10) the verifier requires a checked integer subscript of native type int here'),
    case('local 3', 'aggregate-literal', 'meta', ('wrong-size', '[3]int', '[4]int'), rules='program-odin'),
    case('local N', 'aggregate-literal resolution', 'meta declaration',
         ('lose-name', '[N]int', '[3]int'), ('change-definition', 'N :: 3', 'N :: 4'), rules='names-scope'),
    result('N', 2), result('N+0', 2), result('1+N', 3), result('N*2', 4),
    case('result direct', 'symbolic-length resolution', 'meta', ('change-return', '-> [N]T', '-> [N+1]T'),
         areas='generic collection', rules='names-scope', lengths=((2, 2),)),
    case('local generic', 'symbolic-length computed-length resolution', 'meta return',
         ('drop-offset', '[N+1]T', '[N]T'), areas='generic collection', rules='names-scope', lengths=((2, 3),)),
    case('body 0', 'symbolic-length resolution', 'meta', ('wrong-slot', 'a[0]', 'a[1]'),
         areas='generic collection', rules='names-scope', lengths=((2,),)),
    case('body N-1', 'symbolic-length instance-read read-path index-arithmetic', 'path-helper value-read',
         ('change-offset', 'else N-1)', 'else N-2)'), ('wrong-builtin', 'generic_sub(N,1,', 'generic_sub(N,2,'),
         areas='generic collection', rules='names-scope index-sequence', lengths=((2,),), reads=(((2, 'int'),),)),
    guard('alias', OFFSET, ('change-alias', 'Triple :: [3]', 'Triple :: [4]'),
          families='aggregate-literal resolution', rules='names-scope'),
    case('comparison switch i', 'array switch read-path', 'statement-switch path-helper',
         ('change-condition', ') < (2)', ') > (2)'), areas='control collection', rules='index-sequence eval-choice switch-compare'),
    case('comparison switch i+j', 'array switch read-path index-arithmetic', 'statement-switch path-helper',
         ('change-condition', ') < (2)', ') > (2)'), SUM, areas='control collection', rules='index-sequence eval-choice switch-compare'),
)

CASES = CORE + EXTRA

# The local-site reader has a separate, narrower judgment. Preserve the
# original two literal forms and require the inner access as well as the outer.
LOCAL = ('i', '-i+1', '(i)', '1+i', 'i+j', 'i*2', 'i*2-1', 'i+(j-1)', 'i+j*2',
         'a[i]', 'i+pick()', 'pick(i)', 'write i+j', 'slice i+j')


def sites():
    for name in LOCAL:
        source = SURVEY[name]['source']
        if source.count('[1,2,3]') != 1:
            raise ValueError(f'{name}: missing inferred array')
        rules = ['index-view' if name == 'slice i+j' else 'index-sequence'] * (2 if name == 'a[i]' else 1)
        yield name, 'inferred', source, ['expr-array', *rules]
        yield name, 'explicit', source.replace('[1,2,3]', '[3]int{1,2,3}'), rules


# Counts are source *sites*, not executions or helper invocations. A swap has
# four subscripts but one store statement. A slice inside a read contributes
# one section independently of the subscript. A loop body is counted once.
MULTIPLE = {
    'nested-field': 2, 'mix-read-write': 2, 'mix-swap': 4, 'mix-overlap': 2,
    'mix-grid-store': 2, 'mix-nested': 2, 'mix-closed-nested': 3, 'mix-nested-place': 3,
    fixture('a[i]'): 2, fixture('nested i'): 2, fixture('nested i+j'): 2,
}


def index_sites(case):
    families = set(case.families.split())
    counts = {}
    if 'indexed-write' in families:
        counts['indexed_stores'] = 1
    if 'indexed-slice' in families:
        counts['sections'] = 1
    if families & {'read-path', 'indexed-write'}:
        counts['indices'] = MULTIPLE.get(case.name, 1)
    if case.schedule:
        for marker, field in (('[]', 'indices'), ('[:]', 'sections')):
            total = sum(event.endswith(marker) for event in case.schedule)
            if total:
                counts[field] = total
    return counts
