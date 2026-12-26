"""Production review must survive changes of name, scope and implementation."""
from copy import deepcopy
import json
import sys
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tools import check_semantics as spec, check_vet_proof as audit
from tools import translation_boundary as boundary, translation_coverage as coverage
from tools import translation_correspondence as links, translation_gate as gate
from tools.check_vet_source import kernel


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.review = coverage.load_review()
        cls.data = boundary.load(links.LEDGER)
        cls.report = gate.inventory()

    def test_no_extra_credit_for_review(self):
        report = self.report
        self.assertEqual(report['counts'], coverage.counts(report['rules'].values()))
        self.assertEqual(report['connections'], coverage.connections(report['rules'].values()))
        index = report['correspondence']
        self.assertEqual(set(index['groups']), set(self.review['groups']))
        self.assertEqual(set(index['modules']), set(index['signatures']))
        for group, inputs in index['groups'].items():
            self.assertEqual({k.split('.')[0] for k in inputs},
                             set(report['boundary']['surfaces'][group]))
        for theorem in report['theorems'].values():
            self.assertEqual(theorem['interface'], index['modules'][Path(theorem['file']).stem])
        mapped = set()
        for k, rule in report['rules'].items():
            evidence = rule['correspondence']
            self.assertEqual(set(evidence['inputs']), set(rule['obligations']))
            for name, facts in evidence['inputs'].items():
                self.assertTrue(facts)
                for fact in facts:
                    self.assertTrue(evidence['requirements'][fact]['locations'])
                if not rule['obligations'][name]['model']:
                    mapped.add(k+'/'+name)
        self.assertEqual(len(mapped), report['counts']['open'])
        self.assertIn('index-sequence/representation', mapped)
        self.assertIn('vet-verdict/interaction', mapped)
        self.assertEqual(links.render(report, links.DOC.read_text()), links.DOC.read_text())

    def test_drilldown_reaches_written_functions(self):
        result = subprocess.check_output([sys.executable,'tools/check_semantics.py',
                                          '--rule','names-import'], cwd=spec.ROOT)
        case = json.loads(result)['correspondence']
        facts = case['inputs']['extent']
        self.assertIn('selection.files', facts)
        self.assertIn('binding.names', facts)
        item = case['requirements']['binding.names']
        point = item['locations'][item['sites'].index('rust/src/lower.rs#imports')]
        line = (spec.ROOT/point['file']).read_text().splitlines()[point['line']-1]
        self.assertIn('fn imports(', line)
        self.assertEqual(item['stage'], '8.12d')
        self.assertIn('printing.names', case['inputs']['interaction'])

    def reject(self, mutate, message):
        candidate = deepcopy(self.data)
        mutate(candidate)
        with self.assertRaisesRegex(ValueError, message):
            links.validate(candidate, self.report, self.review)

    def test_missing_duplicated_and_wrong_proof_routes(self):
        for mutate, message in [
            (lambda d: d['interfaces']['local']['modules'].remove('ThorLocalTyping'), 'unclassified model'),
            (lambda d: d['interfaces']['local']['modules'].append('ThorProjectProgram'), 'duplicate model'),
            (lambda d: d['interfaces']['local'].update(examples=['ThorProjectProgram.binding']), 'unrelated'),
            (lambda d: d['interfaces']['local'].update(inputs=[]), 'reference'),
            (lambda d: d['interfaces']['local'].update(inputs=['syntax.unknown']), 'reference'),
            (lambda d: d['interfaces']['local'].update(examples=['ThorLocalTyping.missing']), 'reference'),
            (lambda d: d['interfaces']['local'].update(complete=True), 'fields'),
        ]:
            with self.subTest(message=message):
                self.reject(mutate, message)

    def test_no_scope_reduction_or_bootstrapping(self):
        for mutate, message in [
            (lambda d: d.update(verified=True), 'schema'),
            (lambda d: d.update(schema=True), 'schema'),
            (lambda d: d['facts'].pop('logic.kernel'), 'assumption'),
            (lambda d: d['facts']['syntax.packet'].update(stage='8.13d'), 'retirement'),
            (lambda d: d['facts']['native.operations'].update(stage='8.12d'), 'retirement'),
            (lambda d: d['facts']['dispatch.all'].update(requires='  '), 'requirement'),
            (lambda d: d['facts']['binding.calls'].update(sites=['tools/check_vet_proof.py#audit_script']), 'no production'),
            (lambda d: d['facts']['binding.names'].update(sites=['proofs/ThorBoundary.lean#compose']), 'unreviewed'),
            (lambda d: d['facts']['syntax.bytes'].update(sites=['rust/src/main.rs']), 'missing declaration'),
            (lambda d: d['facts']['syntax.bytes'].update(sites=['rust/src/main.rs#missing']), 'ambiguous'),
            (lambda d: d['fields']['ThorStageCache.Key'].update(scope='some'), 'structure scope'),
            (lambda d: d['fields']['ThorStageCache.Key']['links'].update(env=['not-a-requirement']), 'reference'),
            (lambda d: d['pilot']['inputs'].remove('intent.availability'), 'pilot'),
            (lambda d: d['pilot']['inputs'].remove('delivery.handoff'), 'pilot'),
            (lambda d: d['pilot']['rules'].remove('fn-result'), 'pilot'),
        ]:
            with self.subTest(message=message):
                self.reject(mutate, message)

    def test_open_routes_are_an_exact_partition(self):
        for mutate, msg in [
            (lambda d: d['routes'].pop(), 'route mismatch'),
            (lambda d: d['routes'].append(d['routes'][0]), 'duplicate route'),
            (lambda d: d['routes'][0].update(extra=['dispatch.calls']), 'route mismatch'),
            (lambda d: d['routes'][0].update(extent=['native.operations']), 'implementation'),
            (lambda d: d['routes'][0].update(extent=['dispatch.calls']*2), 'reference'),
            (lambda d: next(r for r in d['routes'] if 'representation' in r).pop('representation'),
             'index-sequence/representation'),
        ]:
            with self.subTest(message=msg):
                self.reject(mutate, msg)

    def test_unique_declarations_only(self):
        for path, source in [('a.rs', 'pub(crate) fn choose<T>() {}'),
                             ('a.odin','choose :: proc() {}'),
                             ('a.thor','choose :: fn() -> int { 1 }'),
                             ('a.py','def choose(): pass')]:
            owners = {path:{'group':'dispatcher'}}
            for n in [0,1,2]:
                code = '// choose()\n' + (source+'\n') * n
                if n == 1:
                    position = links.site(path+'#choose', owners, {path:code})
                    self.assertEqual(position['line'],2)
                else:
                    with self.assertRaisesRegex(ValueError,'ambiguous'):
                        links.site(path+'#choose', owners, {path:code})

    def test_compiler_inputs_are_reviewed_and_hashed(self):
        compiler = boundary.load(boundary.CASES)['compiler']
        inputs = links.build_inputs(compiler, self.review['sources'])
        self.assertEqual(set(inputs),set(compiler['includes']) | set(compiler['dependencies']))
        for path in ['cli/help.json','rust/Cargo.lock','rust/data/memory-startup.json']:
            broken = deepcopy(self.review['sources'])
            broken[path]['sha256'] = '0'*64
            with self.assertRaisesRegex(ValueError, 'stale build input'):
                links.build_inputs(compiler, broken)
        compiler['includes']['thor'] = self.review['sources']['thor']['sha256']
        with self.assertRaisesRegex(ValueError,'outside compiler identity'):
            links.build_inputs(compiler, self.review['sources'])

    def test_new_inputs_invalidate_source_review(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/'rust').mkdir()
            (root/'rust/build.rs').touch()
            for name in ('thor','thor-rust','rust/Cargo.toml','rust/Cargo.lock',
                         'cli/help.json','.cargo/config.toml','rust/data/more/key.json'):
                path = root/name
                path.parent.mkdir(exist_ok=True, parents=True)
                path.write_bytes(b'first')
                old = coverage.fingerprints(root)
                path.write_bytes(b'other')
                new = coverage.fingerprints(root)
                self.assertNotEqual(old[name], new[name])

    def test_old_floor_is_enforced_during_transition(self):
        current = gate.load(gate.FLOOR)
        old = deepcopy(current)
        old['schema'] = 1
        for name in ('interfaces','requirements','pilot','fields'):
            del old[name]
        for row in old['rules'].values():
            del row['open']
        gate.preserve(old,current)
        with self.assertRaisesRegex(ValueError,'unknown translation floor'):
            gate.preserve(current,old)
        old['rules']['names-import']['domain'] = 'different'
        with self.assertRaisesRegex(ValueError,'domain'):
            gate.preserve(old,current)

    def test_previous_floor_protects_open_prose_and_correspondence(self):
        original = gate.load(gate.FLOOR)
        for change, msg in [
            (lambda d: d['rules']['names-import']['obligations']['extent'].update(scope='only one file'), 'open obligation'),
            (lambda d: d['rules']['names-import']['correspondence']['inputs'].update(extent=['syntax.bytes']), 'open obligation'),
            (lambda d: d['correspondence']['facts']['cache.front'].update(stage='8.12b'), 'requirement'),
            (lambda d: d['correspondence']['interfaces']['local']['inputs'].remove('syntax.packet'), 'interface'),
            (lambda d: d['correspondence']['fields']['ThorProjectUnits.Decl']['links'].pop('privacy'), 'fields'),
            (lambda d: d['correspondence']['pilot']['rules'].pop(), 'pilot'),
        ]:
            data = deepcopy(self.report)
            change(data)
            with patch.object(gate,'test_names',return_value=original['tests']):
                after = gate.snapshot(data, original['projects'])
            with self.subTest(msg=msg), self.assertRaisesRegex(ValueError, msg):
                gate.preserve(original, after)


class Premises(unittest.TestCase):
    def test_structures_cannot_acquire_an_unassigned_proof_condition(self):
        source = {'M.Check':dict(binders=[dict(name='input',proposition=False),
                                         dict(name='valid',proposition=True)])}
        classified = {'M.Check':dict(scope='propositions',links={'valid':['syntax.bytes']})}
        for mutate in [
            lambda d: d['M.Check']['binders'].append(dict(name='agrees',proposition=True)),
            lambda d: d['M.Check']['binders'][1].update(proposition=False),
            lambda d: d.update(other=d['M.Check']),
            lambda d: d.clear(),
        ]:
            changed = deepcopy(source)
            mutate(changed)
            with self.assertRaises(ValueError):
                links.check_fields(changed,classified)
        links.check_fields(source,classified)
        self.assertEqual(source['M.Check']['binders'][1]['requirements'],['syntax.bytes'])
        classified['M.Check']['scope'] = 'all'
        with self.assertRaisesRegex(ValueError,'input'):
            links.check_fields(source,classified)
        classified['M.Check']['links']['input'] = ['syntax.packet']
        links.check_fields(source,classified)

    def test_kernel_includes_implicit_private_and_structure_inputs(self):
        models = ['Part','Other']
        source = ('structure Part.Facts where\n  flag : Bool\n  ready : flag = true\n')
        body = ('import Part\nnamespace Other\nprivate theorem identity {f : Part.Facts} '
                '(ok : f.flag = true) : f.flag = true := ok\nend Other\n')
        index = {'Other.identity': dict(file='proofs/Other.lean',private=True)}
        config = dict(interfaces={'values':dict(modules=['Part']), 'calls':dict(modules=['Other'])})
        with kernel(()) as (lean, script):
            def write(name, text):
                local = script.with_name(name+'.lean')
                local.write_text(text)
                lean('-R',str(script.parent),'-o',str(local.with_suffix('.olean')),str(local))

            def capture(text):
                write('Other',text)
                script.write_text(audit.audit_script(models,[],premises=index))
                output = lean(str(script))
                rows = audit.read_premises(output,index,models)
                return rows, audit.premise_index(rows,config)

            write('Part',source)
            rows, before = capture(body)
            links.check_fields(rows['structure'], {'Part.Facts':dict(scope='propositions',
                               links={'ready':['static.effects']})})
            claim = rows['theorem']['Other.identity']
            self.assertTrue(claim['binders'][0]['implicit'])
            self.assertEqual(claim['binders'][0]['interfaces'], ['calls','values'])
            self.assertTrue(claim['binders'][1]['proposition'])
            self.assertTrue(rows['structure']['Part.Facts']['binders'][1]['proposition'])
            _, renamed = capture(body.replace('ok', 'givenProof'))
            self.assertEqual(renamed, before)
            _, weakened = capture(body.replace('(ok :', '(_extra : False) (ok :'))
            self.assertNotEqual(weakened['Other'], before['Other'])
            self.assertEqual(weakened['Part'], before['Part'])
            write('Part',source.replace('flag = true','flag = true ∧ True'))
            _, changed = capture(body)
            self.assertNotEqual(changed['Part'], before['Part'])

    def test_premises_must_match_declared_origin_visibility_and_cardinality(self):
        index = {'M.sample':dict(file='proofs/M.lean',private=True)}
        row = dict(kind='theorem',name='M.sample',module='M',private=True,
                   binders=[],signature='Bool',statement='True')
        line = 'PREMISE '+json.dumps(row)+'\n'
        for text in ('',line*2,line.replace('"M"', '"N"'),line.replace('true','false'),
                     line.replace('M.sample','M.other')):
            with self.assertRaises(ValueError):
                audit.read_premises(text,index,['M','N'])


class BuildIdentity(unittest.TestCase):
    def test_data_only_changes_rebuild_the_embedded_revision(self):
        # Exercise the real build script against a disposable crate. Reuse
        # downloaded Cargo dependencies, never alter the working data files.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            crate = root/'rust'
            (crate/'src').mkdir(parents=True)
            (crate/'data').mkdir()
            (root/'cli').mkdir()
            for name in ('build.rs','Cargo.lock'):
                shutil.copyfile(spec.ROOT/'rust'/name,crate/name)
            manifest = (spec.ROOT/'rust/Cargo.toml').read_text()
            sha = manifest.split('[build-dependencies]\n')[1].splitlines()[0]
            (crate/'Cargo.toml').write_text(
                '[package]\nname="thor-rust"\nversion="0.1.0"\nedition="2021"\n'
                '[build-dependencies]\n'+sha+'\n')
            (crate/'src/main.rs').write_text('fn main(){println!("{}",env!("THOR_COMPILER_REVISION"));}\n')
            files = [root/name for name in boundary.load(boundary.CASES)['compiler']['includes']
                     if name.endswith('.json')]
            for p in files:
                p.write_text('{}')

            def build():
                result = subprocess.run(['cargo','run','--offline','--quiet','--target-dir',str(root/'out')],
                                        cwd=crate,text=True,capture_output=True,timeout=180,check=True)
                return result.stdout.strip()
            first = build()
            self.assertRegex(first,r'^[0-9a-f]{64}$')
            for path in files:
                path.write_text('[]')
                changed = build()
                self.assertNotEqual(first,changed,path)
                path.write_text('{}')
                restored = build()
                self.assertEqual(first,restored,path)
