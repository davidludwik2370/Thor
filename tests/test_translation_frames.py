"""Compare the raw Odin parser packet with Rust and an independent Lean projection."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests import test_rust_compiler as base, test_translation_frontend as prior
from tools.check_vet_source import kernel

RANGE = '''package main
import "core:fmt"
Number :: int
main :: proc() {
    for Number: Number in 1..=3 { fmt.println(Number) }
}
'''

COMP = '''package main
main :: proc() {
    xs := []int{1,2}
    result := [xs+1 for xs in xs if xs>0]
    delete(result)
}
'''


def seq(items):
    return '[' + ','.join(items) + ']'


def span(x):
    return f'({x[0]},{x[1]})'


def edges(roles, groups, render):
    left = seq(f'({json.dumps(k)},{render(v)})' for k, v in roles)
    right = seq(f'({json.dumps(k)},{seq(map(render, vs))})' for k, vs in groups)
    return f'⟨{left},{right}⟩'


def project(packet):
    rows, features, mutable, parts = [], [], [], []
    for i, n in enumerate(packet['nodes']):
        parent = n['parent']
        up = 'none' if parent == -1 else f'some {parent}'
        if n['mutable']:
            mutable.append(i)
        roles = sorted((k, v) for k, v in n['roles'].items() if v != [-1, -1])
        refs = edges(roles, sorted(n['lists'].items()), span)
        rows.append(f'⟨"{n["kind"]}",({n["start"]},{n["end"]}),{up},'
                    f'{json.dumps(n["name"], ensure_ascii=False)},{json.dumps(n["op"])},{n["bounds_check"]},{refs}⟩')
    for f in packet['features']:
        if f['kind'] == 'Comprehension':
            names = [('type', 'container_type'), ('key', 'key'), ('output', 'output'), ('cond', 'condition')]
            values = seq(f'("{k}",{span(f[v])})' for k, v in names if f[v] != [-1, -1])
            parts.append(f'(({f["start"]},{f["end"]}),{values})')
        sel = f['selector']
        selector = 'none' if sel == [-1, -1] else 'some ' + span(sel)
        features.append(f'⟨"{f["kind"]}",({f["start"]},{f["end"]}),{selector}⟩')
    promoted = [i for i,n in enumerate(packet['nodes']) if n.get('using_field') and n['kind'] == 'Field']
    return f'⟨{seq(rows)},{seq(features)},{mutable},{seq(parts)},{promoted}⟩'


def observations(table):
    rows = []
    for kind, scopes, target, roles, groups in table:
        found = 'none' if target is None else 'some ' + span(target)
        refs = edges(roles, groups, str)
        rows.append(f'("{kind}",{scopes},{found},{refs})')
    return seq(rows)


class Frames(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        prior.Frontend.setUpClass.__func__(cls)
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.parser = Path(tmp.name)/('parser.exe' if os.name == 'nt' else 'parser')
        subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'build', base.ROOT/'frontend',
                        '-custom-attribute:synchronizes', '-out:'+str(cls.parser)],
                       cwd=base.ROOT, check=True, timeout=180)

    def read(self, path):
        raw = subprocess.check_output([self.parser, path], timeout=60)
        packet = json.loads(raw)
        dump = self.root/'original.json'
        dump.write_bytes(raw)
        rows = subprocess.check_output([self.observer, '--table', path, dump], timeout=60)
        return packet, json.loads(rows)

    def test_typed_range(self):
        for text, expected in [
                (RANGE, '1\n2\n3\n'),
                (RANGE.replace('for Number: Number in 1..=3', 'data :> []int{8,9}; for _, (Number: Number) in data'),
                 '0\n1\n')]:
            self.source.write_text(text)
            for flags in ([], ['--apply']):
                result = self.invoke('rust', 'vet', flags=flags, directory=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertNotIn('declared but not used', result.stderr + result.stdout)
                self.assertEqual(self.source.read_text(), text)
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                run = self.invoke('rust', flags=flags, directory=True)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout, expected)
        self.source.write_text(RANGE.replace('Number: Number', 'Number: int'))
        vet = self.invoke('rust', 'vet', directory=True)
        self.assertEqual(vet.returncode, 0, vet.stderr)
        self.assertIn("'Number' declared but not used", vet.stderr + vet.stdout)

    def check_edges(self, nodes, table):
        # Build a separate interval index. Empty groups, repetitions and
        # equal-span nodes are significant. A descendant beats a fallback.
        spans = {}
        parents = []
        for i, node in enumerate(nodes):
            parent = node['parent']
            self.assertTrue(parent == -1 if i == 0 else 0 <= parent < i)
            parents.append([] if i == 0 else [parent, *parents[parent]])
            spans.setdefault((node['start'], node['end']), []).append(i)

        def resolve(i, extent):
            matches = [j for j in spans.get(tuple(extent), ()) if j != i]
            if matches:
                return next((j for j in matches if i in parents[j]), matches[0])
            return None

        def opens(i):
            kind = table[i][0]
            chain = parents[i]
            if kind == 'Block':
                return table[chain[0]][0] not in {'When', 'CompileSwitch', 'ForeignBlock'}
            if kind == 'Case':
                return table[chain[1]][0] != 'CompileSwitch'
            return kind in {'File', 'Procedure', 'ProcedureType', 'StructType', 'UnionType', 'For', 'If',
                            'Range', 'Switch', 'TypeSwitch'}

        for i, (node, row) in enumerate(zip(nodes, table)):
            expected = [j for j in [i, *parents[i]] if opens(j)]
            self.assertEqual(row[1], expected, (i, row[0]))
            groups = [[key, [j for value in entries if (j := resolve(i, value)) is not None]]
                      for key, entries in sorted(node['lists'].items())]
            self.assertEqual(row[4], groups, (i, row[0]))

    def test_scope_contexts(self):
        # Synthetic packets test the scope decision, independent of grammar
        # reachability. Block and Case depend on two different ancestors.
        # Keep only one grandparent's slice of the product in memory.
        from tools import translation_coverage
        tags = sorted(translation_coverage.load_review()['syntax'])
        self.source.write_text('x')
        packet = self.root/'context.json'

        def node(kind, parent):
            return dict(kind=kind,parent=parent,start=0,end=1,lists={})

        for grand in tags:
            with self.subTest(grand=grand):
                nodes = [node('File',-1),node('Ident',0),node(grand,1)]
                for parent in tags:
                    i = len(nodes)
                    nodes.append(node(parent,2))
                    nodes.extend(node(tag,i) for tag in tags)
                packet.write_text(json.dumps(dict(nodes=nodes,features=[],edits=[],selections=[])))
                result = subprocess.check_output([self.observer,'--table',self.source,packet],timeout=60)
                table = json.loads(result)
                self.assertEqual([row[0] for row in table],[n['kind'] for n in nodes])
                self.check_edges(nodes,table)


    def test_packets(self):
        # Use the original parser output here. The ast command serializes a
        # tree which has already passed through the feature overlay once.
        kinds, projects = set(), set()
        for path in sorted((base.ROOT/'examples').glob('*/*.thor')):
            with self.subTest(path=path):
                packet, table = self.read(path)
                nodes = packet['nodes']
                self.assertEqual(len(table), len(nodes))
                self.assertTrue(nodes)
                tags = [n['kind'] for n in nodes]
                for f in packet['features']:
                    kind = f['kind']
                    kinds.add(kind)
                    if kind in {'MatrixRowMajor', 'MatrixColumnMajor'}:
                        continue
                    base_kind = {'PureFunction': 'Procedure', 'PureFunctionType': 'ProcedureType',
                                 'ImplicitReturn': 'Return', 'ComprehensionBody': 'Procedure',
                                 'CompileSwitch': 'Switch'}.get(kind, 'Call')
                    indices = [i for i, n in enumerate(nodes) if tags[i] == base_kind and
                               (n['start'], n['end']) == (f['start'], f['end'])]
                    self.assertTrue(indices, (kind, f['start'], f['end']))
                    if kind not in {'PureFunction', 'PureFunctionType', 'ImplicitReturn'}:
                        tags[indices[0]] = kind
                self.assertEqual(tags, [r[0] for r in table])
                self.check_edges(nodes, table)
                projects.add(path.parent.name)
        self.assertTrue({'demo', 'slice_access', 'comprehensions'}.issubset(projects))
        self.assertTrue({'Run', 'SwitchExpr', 'Interpolation', 'ComprehensionBody'}.issubset(kinds))

    def test_union_parameter_does_not_capture_pure_call(self):
        declaration = 'Choice :: union($T: typeid) { T, bool }'
        function = 'T :: fn(n:int)->int { n+1 }'
        for order in ((declaration,function),(function,declaration)):
            text = '\n'.join(('package main',*order,'f :: fn(n:int)->int { T(n) }',
                              'main :: proc() { if f(41)!=42 { panic("union shadow") } }',''))
            self.source.write_text(text)
            for mode in ([], ['-disable-assert'],base.UNCHECKED):
                with self.subTest(first=order[0],mode=mode):
                    result = self.invoke('rust',flags=mode,directory=True)
                    self.assertEqual(result.returncode,0,result.stdout+result.stderr)

    def test_generic_frames(self):
        checks = ['import ThorFrontResolve', 'open ThorFrontResolve', 'set_option maxRecDepth 12000',
                  'set_option maxHeartbeats 12000000']
        for i,parts in enumerate((
            ('Choice :: union($T:typeid) {T,bool}', 'T :: proc(x:int)->int{return x+1}'),
            ('T :: proc(x:int)->int{return x+1}', 'Choice :: union($T:typeid) {T,bool}'),
            ('Choice :: struct($T:typeid) {member:T}', 'T :: proc(x:int)->int{return x+1}'),
            ('id :: proc(x:$T)->T{return x}', 'T :: proc(x:int)->int{return x+1}'),
        )):
            text = '\n'.join(('package main',*parts,'f :: proc(n:int)->int{return T(n)}',
                              'main :: proc(){if f(41)!=42 {panic("binding")}}',''))
            self.source.write_text(text)
            packet, table = self.read(self.source)
            nodes = packet['nodes']
            self.check_edges(nodes, table)
            places = {n['start']:j for j,n in enumerate(nodes) if n['kind']=='Ident'}
            use = places[text.index('T(n)')]
            generic = places[text.index('$T')+1]
            outer = places[text.index('T :: proc')]
            self.assertEqual(table[use][2], table[outer][2])
            self.assertIsNotNone(table[use][2])
            self.assertNotEqual(table[use][2],table[generic][2])
            self.assertIsNotNone(table[generic][2])
            checks += [f'def p{i} : Input := {project(packet)}',
                       f'def src{i} : List Nat := {list(text.encode())}',
                       f'example : accepts src{i} p{i} {observations(table)} = true := by decide +kernel']
            for site, field, value in ((use,2,table[generic][2]), (generic,2,table[outer][2]),
                                       (generic,1,table[generic][1][1:])):
                bad = copy.deepcopy(table)
                bad[site][field] = value
                checks.append(f'example : accepts src{i} p{i} {observations(bad)} = false := by decide +kernel')
            if i < 2:
                for mode in ([], ['-disable-assert'],base.UNCHECKED):
                    result = self.invoke('rust',flags=mode,directory=True)
                    self.assertEqual(result.returncode,0,result.stdout+result.stderr)
        with kernel(prior.modules('ThorFrontResolve')) as (run,path):
            path.write_text('\n'.join(checks)+'\n')
            run(str(path))


    def test_links(self):
        checks = ['import ThorFrontResolve', 'open ThorFrontResolve', 'set_option maxRecDepth 8000',
                  'set_option maxHeartbeats 4000000']
        for i, text in enumerate([RANGE, prior.SWITCH, COMP,
                                  'package main\nmain :: proc() { α := 1; { α := α+1; _ = α } }\n',
                                  'package main\nf :: fn(n: int) -> int { n+1 }\nmain :: proc() {}\n']):
            self.source.write_bytes(text.encode())
            packet, table = self.read(self.source)
            checks += [f'def p{i} : Input := {project(packet)}',
                       f'def src{i} : List Nat := {list(text.encode())}',
                       f'def expected{i} : List Observation := {observations(table)}',
                       f'example : accepts src{i} p{i} expected{i} = true := by decide +kernel']
            if i != 0:
                continue
            names = [j for j, n in enumerate(packet['nodes']) if n['name'] == 'Number']
            decl, binder, annotation, use = names
            self.assertEqual(table[annotation][2], table[decl][2])
            self.assertEqual(table[use][2], table[binder][2])
            self.assertNotEqual(table[annotation][2], table[use][2])
            for at, k, wrong in [(annotation, 2, table[binder][2]), (use, 2, None),
                                 (use, 1, [0]), (table[binder][2][0], 3, [])]:
                bad = copy.deepcopy(table)
                bad[at][k] = wrong
                checks.append(f'#guard !accepts src0 p0 {observations(bad)}')
            checks += ['#guard !accepts src0 p0 expected0.reverse',
                       '#guard !accepts src0 p0 expected0.tail',
                       '#guard !accepts src0 {p0 with raw := p0.raw.reverse} expected0',
                       f'#guard !accepts (src0.set {text.index("Number")} 88) p0 expected0']
        with kernel(prior.modules('ThorFrontResolve')) as (run, path):
            path.write_text('\n'.join(checks)+'\n', encoding='utf-8')
            run(str(path))

    def test_from_bytes(self):
        text = '''package main
Index :: int
Count :: int
main :: proc() {
    for n: Index in 1..=3 {
        for Count: Count in 0..<n { _ = Count }
        _ = n
    }
    for Index: Index in 1..=4 { _ = Index }
}
'''
        simple = 'package main\nNumber :: int\nmain :: proc() { for Number: Number in 1..=3 { _ = Number } }\n'
        # Every same-name nested range reads the previous binder twice,
        # then restores it after the block. Generate subjects at each depth.
        nested = []
        body = '_ = n'
        for _ in range(5):
            nested.append('package main\nIndex :: int\nmain :: proc() {\n'
                          'for n: Index in 1..=3 {\n' + body + '\n}\n}\n')
            body = 'for n: Index in n..=n {\n' + body + '\n}\n_ = n'
        checks = ['import ThorFrontRange', 'open ThorFrontRange ThorFrontResolve',
                  'set_option maxRecDepth 10000', 'set_option maxHeartbeats 8000000']
        for i, source in enumerate((simple, text, text.replace('0..<n', 'n..=n'),
                                    simple.replace('proc()', 'proc(  /* empty */  )'),
                                    '// doc\r\n' + simple,
                                    '/* old */\n\n// one\n/* two /* nested */ */\n' + simple,
                                    '// detached\n\n' + simple,
                                    '// leading comment\n' + simple.replace('Number:', 'Number  :'),
                                    text.replace(' in ', ' /* inner /* note */ end */ in ').replace('\n', '\r\n'), *nested)):
            self.source.write_bytes(source.encode())
            packet, table = self.read(self.source)
            self.assertFalse(packet['features'])
            self.assertFalse(any(n['mutable'] for n in packet['nodes']))
            checks += [f'def p{i} : Input := {project(packet)}',
                       f'def src{i} : List Nat := {list(source.encode())}',
                       f'def obs{i} : List Observation := {observations(table)}',
                       f'#guard agrees src{i} p{i}.raw obs{i}']
            if i == 0:
                checks.append('example : agrees src0 p0.raw obs0 = true := by decide +kernel')
            if i != 1:
                continue
            indices = [j for j, n in enumerate(packet['nodes']) if n['kind'] == 'Range']
            outer, inner, _ = indices
            ident = next(j for j, n in enumerate(packet['nodes']) if n['start'] == source.index('n {'))
            self.assertEqual(table[ident][2][0], outer)
            bad = copy.deepcopy(table)
            bad[ident][2] = [inner, inner+2]
            checks.append(f'#guard !agrees src1 p1.raw {observations(bad)}')
            for j, key, value in [(inner, 'parent', outer), (outer+4, 'op', '..<'),
                                  (inner+3, 'kind', 'Literal'), (inner+7, 'end', len(source))]:
                changed = copy.deepcopy(packet)
                changed['nodes'][j][key] = value
                checks.append(f'#guard !agrees src1 ({project(changed)} : Input).raw obs1')
            checks += ['#guard !agrees src1 p1.raw obs1.tail',
                       '#guard !agrees src1 p1.raw.reverse obs1',
                       f'#guard !agrees (src1.set {source.index("..=")+2} 60) p1.raw obs1']
        with kernel(prior.modules('ThorFrontRange')) as (run, path):
            path.write_text('\n'.join(checks)+'\n', encoding='utf-8')
            run(str(path))

    def test_body_and_header_types(self):
        # Also check the native inferred types. Matching the spelling alone
        # would let a mistaken reference to the int-valued loop binder pass.
        for program in (RANGE, RANGE.replace('for Number: Number in 1..=3',
                                             'xs := []int{1}; for _, (Number: Number) in xs')):
            refs = prior.Frontend.observe(self, program)
            outer = program.index('Number ::')
            binder = program.index('Number: Number')
            header = program.index('Number', binder+1)
            body = program.index('Number', header+1)
            self.assertEqual([(i, link[0], ty) for i, name, link, ty in refs if name == 'Number'],
                             [(outer, outer, 'int'), (binder, binder, 'int'),
                              (header, outer, 'int'), (body, binder, 'int')])
        refs = prior.Frontend.observe(self, COMP)
        outer = COMP.index('xs :=')
        binder = COMP.index('xs in')
        source = COMP.index('xs if')
        output = COMP.index('xs+')
        cond = COMP.index('xs>')
        self.assertEqual({i: (link[0], ty) for i, name, link, ty in refs if name == 'xs'},
                         {outer: (outer, '[]int'), source: (outer, '[]int'),
                          binder: (binder, 'int'), output: (binder, 'int'), cond: (binder, 'int')})
