"""Narrow, fixture-specific checks on actual bytes. No Rust or parser calls."""
from collections import Counter
from pathlib import Path
import re

from tools.translation_gate import digest, require


def extent(source, text):
    token = text.encode()
    require(source.count(token) == 1, f'ambiguous source site {text!r}')
    start = source.index(token)
    return start, start + len(token)


def location(source, offset):
    return source[:offset].count(b'\n') + 1, offset - source.rfind(b'\n', 0, offset)


def position(path, source, pos):
    a, b = pos['offset'], pos['end_offset']
    require(Path(pos['file']).resolve() == path and 0 <= a < b <= len(source)
            and location(source, a) == (pos['line'], pos['column'])
            and location(source, b) == (pos['end_line'], pos['end_column']),
            'wrong file, line, column or end position')
    return a, b


def refusal(program, path, errors):
    source = program.source.encode()
    code, reason, site, *related = program.fault
    require(len(errors) == 1, 'missing or secondary refusal')
    error = errors[0]
    require(error.get('code', '') == code and reason in error['msgs'][0]
            and error['stage'] == 'thor', 'wrong diagnostic')
    primary = position(path, source, error['pos'])
    notes = [position(path, source, x['pos']) for x in error.get('related', [])]
    if code == 'thor/fn-owner-cleanup':
        start, _ = extent(source, 'a := make')
        expected = (start, start+1)
        require(notes == [extent(source, 'return value*10 + other')], 'wrong exit')
    else:
        expected = extent(source, site)
        valid = []
        for cleanup in related:
            owner = cleanup[len('delete(')]
            a, b = extent(source, owner+' := make([]int, 2)')
            valid.append([extent(source, cleanup), (a+len('a := '), b)])
        require(notes in (valid or [[]]), 'wrong cleanup or allocation origin')
    require(primary == expected, 'wrong primary span')
    return [list(x) for x in (primary, *notes)]


def trace(path, source, events, errors):
    """All eight events matter, including both copies and the body of the checked fn."""
    def binding(name):
        start, _ = extent(source, name+' :=')
        return start, start+len(name)

    sites = [
        (extent(source, 'proc()')[0], source.rindex(b'}')+1),
        extent(source, 'make([]int, 3)'), binding('a'), binding('saved'), binding('view'),
        extent(source, 'delete(a)'), extent(source, 'v[0]'), extent(source, 'first(view)'),
    ]
    messages = ['Enter main', 'Allocate 3 integers (allocation 1)',
                *[f"Bind '{key}' to allocation 1." for key in ('a', 'saved', 'view')],
                'Release allocation 1.', "The checked fn reads 'v[0]'",
                'Use of allocation 1 after its release.']
    require([position(path, source, e['pos']) for e in events] == sites
            and all(e['message'].startswith(m) for e, m in zip(events, messages)),
            'wrong allocation, binding, release or failure trace')
    findings = [e for e in errors if e.get('code') == 'thor/lifetime']
    require(len(findings) == 1 and findings[0]['certainty'] == 'definite'
            and position(path, source, findings[0]['pos']) == sites[-1],
            'missing definite finding at caller')
    return [list(x) for x in sites]


def mapped(meta, src, dst, source, target):
    require(Path(meta['generated']).resolve() == dst and meta['generated_sha256'] == digest(target)
            and meta['encoding'] == 'utf-8' and meta['version'] == 1
            and meta['sources'] == {str(src): source.decode()}, 'map bound to another file')
    cursor = 0
    for a, b, origin, i, j, kind, direct in meta['segments']:
        require(origin == str(src) and 0 <= i <= j <= len(source)
                and cursor == a < b <= len(target), 'non-covering source map')
        require(type(direct) is bool and (not direct or target[a:b] == source[i:j]),
                'copied source segment changed')
        cursor = b
    require(cursor == len(target), 'missing end of source map')
    for a, b, origin, i, j in [*meta['expansions'], *[r[:2]+r[3:] for r in meta['regions']]]:
        require(origin == str(src) and 0 <= i <= j <= len(source)
                and 0 <= a < b <= len(target), 'invalid helper location')


def ordered(body, *pieces):
    offset = 0
    for part in pieces:
        found = body.find(part, offset)
        require(found >= 0, f'missing or misordered operation {part!r}')
        offset = found + len(part)


def simplify(target):
    return re.sub(r'__thor_[\da-f]{12}_', '@', target.decode())


def expansions(meta, target):
    for a,b,_,i,j in meta['expansions']:
        call = simplify(target[a:b])
        # These controlled snippets have no parentheses in literals here.
        require(call.endswith(')') and call.count('(') == call.count(')'), 'partial expansion')
        yield i,j,call.split('(')[0]


def helpers(meta, target):
    return [(i, j, simplify(target[a:b])) for a, b, kind, _, i, j in meta['regions']
            if kind == 'expression-helper']


def guards(meta, source, target):
    inner = extent(source, 'rows[index(-1)]')
    outer = extent(source, 'rows[index(-1)][index(-2)]')
    work = helpers(meta, target)
    require(Counter((i, j) for i, j, _ in work) == Counter([inner, inner, outer]),
            'missing nested helper origins')
    base, end = inner
    first = f'@access_{base}_{end}'
    last = f'@access_{base}_{outer[1]}'
    for i, j, body in work:
        call = 'index(-1)' if j == end else 'index(-2)'
        line, col = location(source, extent(source, call)[0])
        ordered(body, first if j == end else last+' ::',
                '_base := '+('(@capture_0^)' if j == end else first+'(@capture_0,'),
                '_bound_0 := '+call, '@sequence.normalize(', f',{line},{col},"main"'+'}',
                # This is the source-local directive. Odin separately gates
                # the runtime guard on the global bounds-check flag.
                'checked=true')
        require(body.count('index(') == body.count('@sequence.normalize(') == 1,
                'repeated bound or guard')
    calls = list(expansions(meta, target))
    require(Counter(calls) == Counter([(*inner,first), (*inner,first+'_query'), (*outer,last)]),
            'mismatched expansion and helper')
    ordered(simplify(target), 'fmt.println('+last+'(&(rows), type_of(', first+'_query(')


def reconstruct(program, meta, source, target):
    spans = [(m.start(), m.end()) for m in re.finditer(rb'#run make_box\(INPUT\)', source)]
    work = helpers(meta, target)
    require(len(spans) == 2 and sorted((a,b) for a,b,_ in work) == spans,
            'incomplete reconstruction')
    symbols = []
    for start, end in spans:
        body, = [s for a,b,s in work if (a,b) == (start,end)]
        name = body.strip().split()[0]
        symbols.append(name)
        uses = {key for i,j,key in expansions(meta,target) if (i,j)==(start,end)}
        require(uses == {name}, 'reconstruction applied to another result')
        outer, left, right = [f'@materialized_{start}_{k}' for k in (1,2,3)]
        ordered(body, outer+':=@pure.allocate_dynamic(', left+':=@pure.allocate_slice(',
                outer+'[0]='+left, right+':=@pure.allocate_slice(', outer+'[1]='+right,
                'return @Result{rows='+outer+'}')
        require(body.count('@pure.allocate_') == 3 and body.count(']=') == 6,
                'unexpected allocation or initializer count')
        for row in (left,right):
            for col,value in enumerate(program.facts):
                require(re.search(re.escape(f'{row}[{col}]=')+r'[^;\n]+\('+str(value)+r'\)$',
                                  body, re.M), 'wrong reconstructed payload')
    require(len(set(symbols)) == 2, 'reused result helper identity')
    body = simplify(target)
    cleanups = ['defer pure.destroy(a)', 'defer pure.destroy(b)']
    if program.name == 'nested-omitted':
        cleanups.pop()
    require(body.count('pure.destroy(')==len(cleanups), 'unexpected destruction count')
    ordered(body, 'a := '+symbols[0]+'(', 'b := '+symbols[1]+'(',
            *cleanups, 'a.rows[0][0] = 42',
            'b.rows[1][1] = 17', 'fmt.println(a.rows[0], a.rows[1], b.rows[0], b.rows[1])')


def specialization(program, body):
    ns = [1, 6 if program.name == 'captured-run-control' else 4]
    ordered(body, 'outer :: proc($N:int)', 'add :: proc(x:int)', 'when !(',
            '#panic(', 'return x+N', f'fmt.println(outer(1),outer({ns[1]}))')
    checked = re.findall(r'N==(\d+)', body)
    require(sorted(map(int, checked)) == ns, 'wrong checked specializations')
    folded = re.findall(r'procedure_of\(add\(4\)\)\),0\)\((\d+)\) when \(\(N == int\((\d+)\)\)\)', body)
    if program.flags:
        require(not folded and 'return x+N}; return add(4) }' in body, 'required-only call changed')
    else:
        require(sorted((int(n), int(x)) for x,n in folded) == [(n, n+4) for n in ns],
                'wrong specialization payload or selection')
        fallback = 'else add(4)' if program.name == 'captured-call' else 'else @expression_error_'
        require(fallback in body, 'wrong mandatory/automatic fallback')


def effects(program, meta, target):
    """These checks refer to the controlled snippets only. No claim of parsing general Odin."""
    k = program.name
    body = simplify(target)
    if k.startswith('choose'):
        ordered(body, 'a := @pure.checked_make(', 'b := @pure.checked_make(', 'a[1] = 7', 'b[1] = 4',
                'if flag {', 'keep = a', 'view = a[1:]', 'defer delete(b)', 'continue', '} else {',
                'keep = b', 'view = b[1:]', 'defer delete(a)', 'break', 'defer delete(keep)',
                'return @pure.checked_callback(read)(view)', 'LEFT :: #config(LEFT, true)',
                'fmt.println(choose(LEFT,first))')
        require(body.count('delete(') == 3 and body.count('checked_callback(') == 1,
                'unexpected cleanup or callback')
    elif k.startswith('order'):
        ordered(body, 'return @pure.checked_callback(read)(v)', 'defer fmt.println("leave")',
                'defer { delete(a); fmt.println("released") }',
                ('defer ' if k == 'order' else '')+'fmt.println("unwind")',
                'fmt.println(take(a[1:], first))')
        require(('defer fmt.println("unwind")' in body) == (k == 'order'), 'wrong registration')
    elif k == 'access':
        ordered(body, 'saved := a', 'view := saved[1:]', 'first(view)', 'delete(a)')
    elif k == 'replaced':
        ordered(body, 'checked_callback(cb)(v[:])', 'saved := rows[0]', 'view := saved[1:]',
                'rows[0] = b', 'invoke(view, cb)', 'delete(saved)', 'invoke(rows[0][1:], cb)',
                'delete(rows[0])', 'return value*10 + other')
    elif k in ('guard', 'shifted'):
        guards(meta, program.source.encode(), target)
    elif k.startswith('nested'):
        reconstruct(program, meta, program.source.encode(), target)
    elif k.startswith('captured-'):
        specialization(program, body)
    elif k.startswith('inline-field-address'):
        ordered(body, 'return &p.right[1].y' if program.parent else 'return &(p.right)[1].y',
                'q := last(&box)', 'before := box', 'box = Box{', 'fmt.println(q^)', 'q^ = 42')
    elif k.startswith('row-spread'):
        start, end = extent(program.source.encode(), 'rows[i][-1:]' if program.parent else 'row[-1:]')
        ordered(body, 'for row, i in ' if program.parent else 'for row in ', 'if len(row) > 0 {',
                f'_part := @access_{start}_{end}(' + ('@capture_0, i,' if program.parent else 'row,'),
                '@comprehension.append_one(', '@comprehension.finish_slice(')
    elif k.startswith('named-zip'):
        if program.parent:
            ordered(body, 'view: #soa[]Row = basic.zip(x=col, y=b[:])')
        else:
            site, _ = extent(program.source.encode(), 'basic.zip(y=b[:], x=col)')
            ordered(body, f'view: #soa[]Row = @zip_{site}(b[:],col,#soa[]Row)',
                    f'@zip_{site} ::', 'return soa_zip(x=p1,y=p0)')
        ordered(body, 'pair := basic.zip(col, b[:])', 'col = b[:]', 'view[1].x += 10', 'pair[0]._1 += 1')
    elif k.startswith('query-parameter'):
        ordered(body, 'wrap::proc(x:$T', '->int{', 'return 42', 'wrap(1,a[:],peek)')
        require(('procedure_of(use(x,a,read))' in body) == (not program.parent)
                and 'return use(' not in body, 'query witness or execution changed')
