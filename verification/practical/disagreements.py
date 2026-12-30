"""Independent expectations for the source/implementation disagreements.

Run from the repository root. A baseline records differences, never approves
them. Report each unsupported or wrong result even if a pilot test currently
expects it. Negative programs are checked without execution.
"""
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import collections
import hashlib
import json
import os
import subprocess

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / 'verification/phase3/fixtures'
EXE = '.exe' if os.name == 'nt' else ''
COMPILER = ROOT / ('rust/target/release/thor-rust' + EXE)


@dataclass(frozen=True)
class Case:
    name: str
    rule: str
    source: str
    expected: str = ''
    sibling: str = ''
    error: str = ''
    flags: tuple = ()


def fixture(name):
    return (FIXTURES / name / 'main.thor').read_text(encoding='utf8')


def replaced(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f'expected one occurrence of {before!r}')
    return source.replace(before, after)


def owners():
    # Each named result or printed body value is independently observable.
    for family, groups in (
        ('mixed', {'12 39': 'before growth list nested projected returned table',
                   '39 12': 'pair', '12': 'owned', '': 'cross'}),
        ('product', {'31 47': 'fields handoff pass relay replace returns',
                     '2 31 47': 'bare group reset', '1 2 31 47': 'shadow',
                     '4 2 31 47': 'explicit', '23 31 47': 'branch',
                     '17 31 47': 'nested', '31': 'paths', '3 2': 'order',
                     '0 3 2': 'swap', '0 1 3 2': 'partial', '31 47 59': 'twice'}),
    ):
        for values, cases in groups.items():
            for name in cases.split():
                key = f'contract-{family}-{name}'
                yield Case(key, 'row calls' if family == 'mixed' else 'product results',
                           fixture(key), ''.join(v+'\n' for v in values.split()))
    yield Case('inline-field-address', 'address identity',
               fixture('inline-field-address'), '8\n4 7 42 0\n')
    yield Case('row-alias', 'drain', replaced(fixture('contract_rows'), '    clear_rows(rows)',
               '    alias := rows[1]\n    alias[0] = 23; fmt.println(alias[0])\n    clear_rows(rows)'),
               '17\n23\n')
    yield Case('parallel-write', 'write contract', replaced(fixture('contracts'),
               'xs[2] = 42', 'xs[0], xs[2] = 7, 42'), '42\n')
    captured = replaced(fixture('nested-bridge'), 'add :: proc', 'add :: fn')
    yield Case('captured-run', 'captured constant', captured, '5 8\n')
    yield Case('captured-call', 'captured constant', replaced(captured, '#run add', 'add'), '5 8\n')


def queries():
    yield Case('query-size', 'unevaluated', '''package main
import "core:fmt"
unselected :: proc(x: int) -> int {
    if x == 0 do panic("unevaluated operand")
    return x
}
main :: proc() { fmt.println(size_of(#run unselected(0)) == size_of(int)) }
''', 'true\n')
    header = 'package main\nimport ti "thor:intrinsics"\n'
    yield Case('query-result', 'unevaluated', header+'''foo :: proc(a: int) -> int { return a }
halt :: proc() -> int { panic("type query executed") }
main :: proc() {
    x: ti.result_type_of(foo(#run halt())) = 0
    _ = x
}
''')
    yield Case('query-pack', 'multi-result expansion', header+'''add :: proc(a, b: int) -> int { return a + b }
zip :: proc(x: int) -> (a: int, b: int) { return x, x }
main :: proc() {
    v: ti.result_type_of(add(zip(1))) = 2
    if v != 2 { panic("sum") }
}
''')
    yield Case('query-outer-spread', 'query arity', header+'''one :: proc(n: int) -> int { return n }
main :: proc() {
    x: ti.result_type_of(..one(1)) = 3
    if x != 3 { panic("type") }
}
''', error='result_type_of requires exactly one call expression')
    yield Case('query-parameter', 'callee generic scope', header+'''peek::proc(a:[]int)->int{return a[0]}
use::proc(x:$U,a:[]int,read:proc(#ro a:[]int)->int)->int{return read(a)}
wrap::proc(x:$T,a:[]int,read:proc(#ro a:[]int)->int)->ti.result_type_of(use(x,a,read)){return 42}
main::proc(){a:=[42];if wrap(1,a[:],peek)!=42{panic("bad")}}
''')
    yield Case('fixed-capacity', 'materialization', '''package main
import "core:fmt"
create :: proc() -> [dynamic; 4]int { return [dynamic; 4]int{1,2} }
main :: proc() {
    a := #run create()
    fmt.println(len(a), cap(a), a[0], a[1])
}
''', '2 4 1 2\n', flags=('--comptime=required',))
    yield Case('selected-alias', 'file-local priority', '''package main
import "core:fmt"
import _ "core:math" / sqrt
main :: proc() { fmt.println(sqrt(f64(9)), read()) }
''', '3 7\n', 'package main\nsqrt :: 7\nread :: proc() -> int { return sqrt }\n')
    yield Case('row-spread', 'visit binding', replaced(fixture('spread-visit-base'),
               '..rows[i][-1:] for row,i', '..row[-1:] for row'), '[2, 3]\n')
    yield Case('named-zip', 'column identity', '''package main
import "core:fmt"
import "thor:basic"
Row :: struct { x, y: int }
main :: proc() {
    a := [3]int{4, 5, 6}
    b := [2]int{7, 8}
    col := a[:]
    view: #soa[]Row = basic.zip(y=b[:], x=col)
    pair := basic.zip(col, b[:])
    col = b[:]
    view[1].x += 10
    pair[0]._1 += 1
    fmt.println(len(view), view[1].x, pair[1]._0, a[1], col[0])
}
''', '2 15 15 15 8\n')


def catalog():
    rows = [*owners(), *queries()]
    if len({x.name for x in rows}) != len(rows):
        raise ValueError('duplicate fixture')
    return rows


def outcome(case, job, response):
    if response.returncode not in (0, 1):
        return 'command failure', str(response.returncode)
    try:
        report = json.loads(response.stderr or '{}')
    except ValueError:
        return 'invalid report', response.stderr[:160]
    if not isinstance(report, dict) or not isinstance(report.get('errors', []), list):
        return 'invalid report', 'malformed diagnostic packet'
    rows = report.get('errors', [])
    if not all(isinstance(row, dict) for row in rows):
        return 'invalid report', 'malformed diagnostic'
    errors = [row for row in rows if row.get('type', 'error') == 'error']
    if response.returncode:
        messages = errors[0].get('msgs') if errors else None
        if not isinstance(messages, list) or not messages or not isinstance(messages[0], str):
            return 'invalid report', 'missing diagnostic'
        reason = messages[0]
        if case.error:
            matched = len(errors) == 1 and reason.startswith(case.error)
            return ('match' if matched else 'wrong diagnostic'), reason
        if 'unevaluated operand' in reason or 'type query executed' in reason:
            return 'unexpected execution', reason
        return 'unexpected refusal', reason
    if errors:
        return 'invalid report', 'success with errors'
    if case.error:
        return 'unexpected acceptance', ''
    if job == 'vet':
        info = report.get('memory_safety', {})
        if not isinstance(info, dict):
            return 'invalid report', 'malformed safety report'
        verdict = info.get('verdict')
        if verdict in ('safe', 'undetermined'):
            return verdict, ''
        return 'unexpected verdict', str(verdict)
    return 'built', ''


def observe(case):
    with TemporaryDirectory(prefix='thor-expectation-') as d:
        wd = Path(d) / 'project'
        wd.mkdir()
        (wd / 'main.thor').write_text(case.source, encoding='utf8')
        if case.sibling:
            (wd / 'lib.thor').write_text(case.sibling, encoding='utf8')

        def call(*args):
            return subprocess.run(args, cwd=wd, text=True, capture_output=True, timeout=60,
                                  env=dict(os.environ, THOR_ROOT=str(ROOT)))

        record = {}
        for action in ('build', 'vet'):
            response = call(COMPILER, action, '--diagnostic-format=json', *case.flags)
            status, reason = outcome(case, action, response)
            if status == 'built':
                run = call(wd / ('project'+EXE))
                if run.returncode:
                    status, reason = 'execution failure', str(run.returncode)
                elif run.stdout != case.expected:
                    status, reason = 'wrong output', run.stdout
                else:
                    status = 'match'
            record[action] = [status, reason.replace(str(wd), '<project>')]
        return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--case', action='append', default=[])
    args = parser.parse_args()
    rows = catalog()
    if set(args.case)-{c.name for c in rows}:
        parser.error('unknown case')
    report = {'compiler': hashlib.sha256(COMPILER.read_bytes()).hexdigest(), 'cases': {}}
    counts = collections.Counter()
    with args.path.open('x', encoding='utf8') as f:
        for c in rows:
            if args.case and c.name not in args.case:
                continue
            result = observe(c)
            report['cases'][c.name] = result
            counts.update(v[0] for v in result.values())
            print(c.name, result['build'][0], result['vet'][0], flush=True)
        json.dump(report, f, indent=2, sort_keys=True)
        f.write('\n')
    print(dict(counts))
    return int(bool(set(counts) - {'match', 'undetermined', 'safe'}))


if __name__ == '__main__':
    raise SystemExit(main())
