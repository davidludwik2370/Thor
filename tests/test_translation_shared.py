"""Before 8.13. Audit actual dependencies and observe ordinary package builds."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as base
from tests.test_translation_local_emission import MODES
from tests.test_translation_scalar import pair
from tools import check_vet_proof as audit, translation_assumptions as claims
from tools.check_vet_source import kernel


class Assumptions(unittest.TestCase):
    def test_transitive_body_and_private_uses_exclude_unused_imports(self):
        models = ['Used', 'Idle', 'Entry']
        index = {'Entry.claim': dict(file='proofs/Entry.lean', private=False)}
        with kernel(()) as (lean, script):
            for name, body in [
                ('Used', 'def Used.need := True\nprivate theorem hidden : Used.need := True.intro\n'
                         'theorem Used.answer : True := hidden\n'),
                ('Idle', 'theorem Idle.answer : True := True.intro\n'),
                ('Entry', 'import Used\nimport Idle\ntheorem Entry.claim : True := Used.answer\n'),
            ]:
                local = script.with_name(name+'.lean')
                local.write_text(body)
                lean('-R', str(script.parent), '-o', str(local.with_suffix('.olean')), str(local))
            with patch.dict(claims.ROOTS, {'Entry.claim': {}}):
                script.write_text(audit.audit_script(models, [], premises=index))
            output = lean(str(script))
            row = audit.read_premises(output, index, models)['theorem']['Entry.claim']
            deps = row['dependencies']
            self.assertEqual(set(deps), {'Used','Entry'})
            self.assertIn('Used.need', deps['Used'])
            self.assertTrue(any(n.endswith('.hidden') for n in deps['Used']))
            self.assertEqual(row['references'], [])

    def test_witnesses_and_proof_arguments_are_accounted_for(self):
        groups = dict(parameters='s', observation='ok')
        row = dict(module='Test', dependencies={'Test':['Test.root']},
                   binders=[dict(name='s', proposition=False),dict(name='ok', proposition=True)])
        info = claims.review(row, 'Test.root', groups, {'Test'})
        self.assertEqual(info['arguments'], {'s':'parameters','ok':'observation'})
        for bad in [dict(parameters='s ok'), dict(parameters='s'),
                    dict(parameters='s', observation='s ok'), dict(parameters='s', proof='ok extra')]:
            with self.assertRaises(ValueError):
                claims.review(row, 'Test.root', bad, {'Test'})
        for deps in [{}, {'Test':['Test.other']}, {'Test':['Test.root'], 'Unknown':['Unknown.root']}]:
            with self.assertRaises(ValueError):
                claims.review(dict(row, dependencies=deps), 'Test.root', groups, {'Test'})

    def test_missing_shared_stage_or_closed_shortcut(self):
        deps = {}
        for n in sorted(claims.SHARED):
            deps.setdefault(n.split('.')[0], []).append(n)
        claims.check_shared(deps)
        for stage in claims.SHARED:
            bad = {m:[n for n in ns if n != stage] for m,ns in deps.items()}
            with self.assertRaisesRegex(ValueError, 'missing shared'):
                claims.check_shared(bad)
        for n in claims.SHORTCUTS | {'ThorScalarNative.run','ThorJoinPilot.ordinaryFile','ThorScalarRust.source'}:
            with self.assertRaisesRegex(ValueError, 'closed translator'):
                claims.check_shared({**deps, n.split('.')[0]:[n]})

    def test_family_uses_real_scanner_lookup_dispatch_and_delivery(self):
        deps = {}
        for n in sorted(claims.FAMILY):
            deps.setdefault(n.split('.')[0], []).append(n)
        claims.check_family(deps)
        for stage in claims.FAMILY:
            bad = {m:[n for n in ns if n != stage] for m,ns in deps.items()}
            with self.assertRaisesRegex(ValueError, 'missing scalar'):
                claims.check_family(bad)
        for n in claims.SHORTCUTS | {'ThorSharedPilot.exampleFile', 'ThorSharedPilot.edits',
                'ThorFamily.agrees', 'ThorFamily.replay', 'ThorSharedRoute.matchesFile'}:
            mod = n.split('.')[0]
            with self.assertRaisesRegex(ValueError, 'shortcut'):
                claims.check_family({**deps, mod:deps.get(mod, [])+[n]})

    def test_original_frontend_cannot_bypass_typed_tree_proof(self):
        deps = {}
        for n in sorted(claims.PACKET):
            deps.setdefault(n.split('.')[0], []).append(n)
        claims.check_packet(deps)
        for stage in claims.PACKET:
            bad = {m:[n for n in ns if n != stage] for m,ns in deps.items()}
            with self.assertRaisesRegex(ValueError, 'missing full packet'):
                claims.check_packet(bad)
        for n in ('ThorSharedPilot.replay','ThorSharedPilot.edits','ThorFamily.replay'):
            mod = n.split('.')[0]
            with self.assertRaisesRegex(ValueError, 'shortcut'):
                claims.check_packet({**deps, mod:deps.get(mod, [])+[n]})

    def test_general_reader_checks_syntax_before_semantics(self):
        for required in (claims.SYNTAX, claims.READER, claims.SELECTION, claims.ANSWERS,
                         claims.TRACE, claims.REPORTS, claims.FRONTEND, claims.RESOLUTION,
                         claims.WALK, claims.GRAPH, claims.TYPED_GRAPH, claims.RESIDUAL,
                         claims.WITNESS, claims.ACCEPTED_GRAPH, claims.LINKS, claims.ENTRY_LINKS,
                         claims.AGREEMENT, claims.UNIFIED, claims.UNIQUE_RUN, claims.COHERENT_GRAPH,
                         claims.REVIEW_ONLY, claims.REQUESTS, claims.CHAIN, claims.IMMUTABLE,
                         claims.EFFECTS,
                         claims.CLOSED_EXIT, claims.MANDATORY, claims.CHECKED_TREE, claims.FULL, claims.BOTH_BUILDS):
            deps = {}
            for n in sorted(required):
                deps.setdefault(n.split('.')[0], []).append(n)
            claims.check_frontend(deps, required)
            for stage in required:
                bad = {m:[n for n in ns if n != stage] for m,ns in deps.items()}
                with self.subTest(missing=stage), self.assertRaisesRegex(ValueError, 'missing frontend'):
                    claims.check_frontend(bad, required)
            banned = ['ThorFamily.replay','ThorSharedPilot.edits','ThorSharedPilot.exampleFile']
            if required not in (claims.FRONTEND, claims.RESOLUTION, claims.RESIDUAL, claims.REVIEW_ONLY,
                                claims.CHECKED_TREE, claims.FULL, claims.BOTH_BUILDS):
                banned += ['ThorFamilyPlan.readPlan','ThorFamilyPacket.tree','ThorSharedRender.render',
                           'ThorFamilyResolution.obligations','ThorFamilyPacket.aligned']
            if required in (claims.WALK, claims.GRAPH, claims.TYPED_GRAPH,
                            claims.WITNESS, claims.ACCEPTED_GRAPH, claims.LINKS, claims.ENTRY_LINKS,
                            claims.AGREEMENT, claims.UNIFIED, claims.UNIQUE_RUN, claims.COHERENT_GRAPH):
                banned += ['ThorFamilyGraph.obligations', 'ThorFamilyGraph.correct',
                           'ThorFamilyFrontend.checked']
            if required in (claims.WALK, claims.GRAPH, claims.TYPED_GRAPH, claims.LINKS, claims.ENTRY_LINKS):
                banned += ['ThorFamilyReport.expected', 'ThorFrontCompose.check',
                           'ThorFrontUnified.verify', 'ThorFrontClosure.fromReport']
            if required in (claims.AGREEMENT, claims.COHERENT_GRAPH, claims.REVIEW_ONLY,
                            claims.CHECKED_TREE, claims.FULL, claims.BOTH_BUILDS):
                banned += ['ThorFrontCompose.check', 'ThorFrontUnified.verify',
                           'ThorFamilyGraph.accepted', 'ThorFrontClosure.fromReport']
            if required == claims.WITNESS:
                banned += ['ThorFamilyGraph.accepted', 'ThorFrontClosure.fromReport']
            for n in banned:
                mod = n.split('.')[0]
                with self.subTest(added=n), self.assertRaisesRegex(ValueError, 'shortcut'):
                    claims.check_frontend({**deps, mod:deps.get(mod, [])+[n]}, required)

    def test_full_reader_needs_no_semantic_or_replay_hypothesis(self):
        for name, groups in claims.ROOTS.items():
            if name.startswith(('ThorFamilyFull.', 'ThorFamilyReview', 'ThorFamilyRequests.')):
                self.assertLessEqual(set(groups), {'parameters', 'domain', 'environment'})
        self.assertEqual(set(claims.ROOTS['ThorFamilyFull.correct']['environment'].split()),
                         {'managed', 'freshName'})
        self.assertEqual(claims.ROOTS['ThorFamilyFull.sameReplay'], {'parameters': 'lib salt s raw args'})
        self.assertEqual(claims.ROOTS['ThorFamilyFull.tree'], {'parameters':'lib f', 'domain':'ok'})

    def test_full_reader_replay_checks_both_routes(self):
        common = claims.FULL | {'ThorFamilyPacket.replay_factor', 'ThorFamily.replay',
                                'ThorSharedPilot.replay'}
        for root, extra in [('ThorFamilyFull.sameReplay', {'ThorFamilyFull.matchesPlan', 'ThorScalar.exact_read'}),
                            ('ThorFamilyFull.replay_iff', {'ThorFamilyPacket.replay_iff',
                                                          'ThorSharedRoute.consumeDir', 'ThorSharedRoute.build'})]:
            ops = common | extra
            deps = {}
            for n in sorted(ops):
                deps.setdefault(n.split('.')[0], []).append(n)
            claims.check_replay(deps, root)
            for n in ops:
                mod = n.split('.')[0]
                bad = {**deps, mod:[d for d in deps[mod] if d != n]}
                with self.subTest(root=root, missing=n), self.assertRaisesRegex(ValueError, 'missing replay'):
                    claims.check_replay(bad, root)
            for n in claims.SHORTCUTS | {'ThorSharedPilot.exampleFile', 'ThorSharedPilot.edits'}:
                mod = n.split('.')[0]
                with self.subTest(root=root, added=n), self.assertRaisesRegex(ValueError, 'shortcut'):
                    claims.check_replay({**deps, mod:deps.get(mod, [])+[n]}, root)

    def test_directory_handoff_requires_reader_checker_and_full_model(self):
        for ops in (claims.HANDOFF, claims.NATIVE, claims.UNIQUE, claims.SOURCES, claims.FILE_CHECK):
            deps = {}
            for name in ops:
                deps.setdefault(name.split('.')[0], []).append(name)
            claims.check_native(deps, ops)
            for name in ops:
                mod = name.split('.')[0]
                altered = {**deps, mod:[n for n in deps[mod] if n != name]}
                with self.subTest(omitted=name), self.assertRaisesRegex(ValueError, 'missing native'):
                    claims.check_native(altered, ops)
            for name in claims.SHORTCUTS | {'ThorScalarRust.execute','ThorSharedPilot.exampleFile',
                                            'ThorFamily.replay','ThorSharedPilot.replay'}:
                with self.subTest(added=name), self.assertRaisesRegex(ValueError, 'shortcut'):
                    claims.check_native({**deps,'extra':[name]}, ops)
        for root in ('ThorHandoffNative.production','ThorHandoffNative.retries','ThorHandoffInstalled.unique',
                     'ThorHandoffFiles.launch_iff'):
            self.assertEqual(set(claims.ROOTS[root]['environment'].split()), {'files','managed'})
            self.assertEqual(set(claims.ROOTS[root]), {'domain','environment','parameters'})

    def test_validator_qualification_is_exact(self):
        from tools.pass_sites import validator_digest
        from tools.translation_sites import Mismatch
        import hashlib
        original = '$a:bool,$b:string,$d:int,T==rawptr,T!=any'
        qualified = '$a:__builtin.bool,$b:__builtin.string,$d:__builtin.int,T==__builtin.rawptr,T!=__builtin.any'
        self.assertEqual(validator_digest(qualified), hashlib.sha256(original.encode()).hexdigest())
        for marker in ('bool','string','int','rawptr','any'):
            for prefix in ('','__builtin.__builtin.','unrelated.'):
                altered = qualified.replace('__builtin.'+marker,prefix+marker)
                with self.subTest(marker=marker, prefix=prefix):
                    try:
                        result = validator_digest(altered)
                    except Mismatch:
                        continue
                    self.assertNotEqual(result,validator_digest(qualified))

    def test_whole_language_obligations_cannot_disappear(self):
        facts = {s: {} for names in claims.DUTIES.values() for s in names.split()}
        data = dict(facts=facts, routes=[dict(rules=['one'], extent=['intent.grammar'])],interfaces={})
        coverage = dict(rules={'one':dict(obligations={'extent':dict(model=None)})})
        with patch.object(claims, 'ROOTS', {}):
            report = claims.audit({}, data, coverage)
            self.assertIsNone(report['universal']['theorem'])
            self.assertEqual(report['open'], {'one/extent':['intent.grammar']})
            for bad in [dict(routes=[]), dict(routes=data['routes']*2),
                        dict(facts=dict(facts, unassigned={})),
                        dict(routes=[dict(rules=['one'], extent=['unknown'])])]:
                with self.assertRaises(ValueError):
                    claims.audit({}, {**data,**bad}, coverage)


def observe(test, root, source, flags, index):
    """Normalize only validated paths in the backend argument vector."""
    subject = root/'subject'
    subject.mkdir(exist_ok=True)
    src = subject/'pilot.thor'
    src.write_bytes(source.encode())
    os.utime(src, ns=(1700000000000000000,)*2)
    snap = root/f'snap{index}'
    profile = root/f'profile{index}.json'
    monitor = base.ROOT/'tests/index_odin_observer.py'
    env = dict(os.environ, THOR_ROOT=str(base.ROOT), THOR_PROFILE=str(profile),
               THOR_INDEX_ODIN=shutil.which(os.environ.get('THOR_ODIN','odin')),
               THOR_INDEX_SNAPSHOT=str(snap))
    proc = subprocess.run([base.RUST, 'build', '.', *flags, '--odin', monitor,
                           '--cache-dir', root/'cache'], cwd=subject, env=env,
                          capture_output=True, text=True, timeout=120)
    test.assertEqual(proc.returncode, 0, proc.stdout+proc.stderr)
    counters = json.loads(profile.read_bytes())['counters']
    test.assertEqual(counters.get('emit.scalar_files',0), 0)
    test.assertEqual(counters.get('verify.scalar_directories'), 1)
    output = subject/'.thor-rust-build'/'subject'
    body = (snap/'pilot.odin').read_bytes()
    test.assertEqual(body, (output/'pilot.odin').read_bytes())
    args = json.loads((snap/'args.json').read_bytes())
    prefix = '-collection:__thor_runtime='
    runtime, = (Path(a[len(prefix):]) for a in args if a.startswith(prefix))
    test.assertTrue((runtime/'sequence').is_dir())
    paths = {str(output):'out', f'-collection:__thor_project={output}':'-collection:__thor_project=out',
             prefix+str(runtime):prefix+'runtime', f'-collection:thor={runtime}':'-collection:thor=runtime',
             '-out:'+str(subject/'subject'):'-out:bin'}
    norm = [paths.get(arg, arg) for arg in args]
    test.assertEqual(norm, ['build','out',*flags,'-collection:__thor_project=out',
                            '-collection:__thor_runtime=runtime','-collection:thor=runtime',
                            '-json-errors','-out:bin','-max-error-count:10000'])
    # Never infer the expected prefix from the backend output under test.
    salt = hashlib.sha256(str(src.resolve()).encode()).hexdigest()[:12]
    while f'__thor_{salt}_' in source:
        salt += '_x'
    test.assertIn(f'__thor_{salt}_pure_validate_'.encode(), body)
    return src.read_bytes(), body, salt, norm


def call_object(test, root, flags):
    # Import the actual directory publication with its own collection roots.
    # Invoke the exported function from an independent package.
    package = root/'subject'/'.thor-rust-build'/'subject'
    data = json.loads((package/'thor-manifest.json').read_bytes())
    collections = [a for a in data['odin_flags'] if a.startswith('-collection:')]
    values = [-2**63, -2**63+1, -1, 0, 9, 10, 2**63-1]
    runner = root/'call.odin'
    code = ('package main\nimport "core:fmt"\n'
            'import calc "subject/.thor-rust-build/subject"\nmain :: proc() {\n')
    code += ''.join(f'    fmt.println(calc.scale({x}))\n' for x in values)
    runner.write_bytes((code+'}\n').encode())
    proc = subprocess.run([os.environ.get('THOR_ODIN','odin'),'run',runner,'-file',*collections,*flags],
                          cwd=root, text=True, capture_output=True, timeout=90)
    test.assertEqual(proc.returncode, 0, proc.stdout+proc.stderr)
    expected = [((9-x)*12 + 2**63) % 2**64 - 2**63 for x in values]
    test.assertEqual([int(n) for n in proc.stdout.splitlines()], expected)


def native_replays(test, lean, script):
    if not base.using_prebuilt_compiler(base.RUST):
        subprocess.run(['python3','tools/build_compiler.py'], check=True, cwd=base.ROOT)
    intro = ('import ThorHandoffNative\nopen ThorScalar ThorSharedPilot\n'
             'set_option maxRecDepth 64000\nset_option maxHeartbeats 50000000\n')
    app = pair()[0]
    lib = pair([('inverted','9','-'),('scaled','12','*')], 'scale','a','calc')[0]
    mode = ['-build-mode:obj','-no-entry-point','-use-single-module']
    extra = pair([('total','999999999','+'),('next','0','-'),('value','19','*')], 'mixed','type_of')[0]
    cases = [(app,[]), (lib,mode), (extra,[]), (app.replace('4 *','5 *'),[]), (app,[])]
    cases.extend([(pair(pkg='type_of')[0],mode), (pair(symbol='type_of',pkg='calc')[0],mode),
                  (pair([('type_of','4','*')],pkg='calc')[0],mode)])
    for options in MODES:
        for name in ('bool', 'string', 'rawptr', 'any'):
            for pkg,build in [('main', []), ('calc', mode)]:
                cases.append((pair(symbol=name, pkg=pkg)[0], build + options))
    for options in MODES[1:]:
        cases.extend([(app,options),(lib,mode+options)])
    with tempfile.TemporaryDirectory() as td:
        root = Path(td).resolve()
        digest = hashlib.sha256(str(root/'subject'/'pilot.thor').encode()).digest()
        prefix = 'abc__thor_'+digest[:6].hex()+'_'
        for opt in MODES:
            cases.extend([(pair(param=prefix+'x_tail')[0],opt),
                          (pair([(prefix+'x_x_tail','2','-')],param='type_of',pkg='calc')[0],mode+opt)])
        cases.append((app,[]))
        for i,(source,flags) in enumerate(cases):
            with test.subTest(case=i,flags=flags):
                s,raw,salt,args = observe(test, root, source, flags, i)
                test.assertEqual(s,source.encode())
                if source == lib:
                    call_object(test, root, flags[len(mode):])
                (script.parent/'actual.thor').write_bytes(s)
                target = script.parent/'actual.odin'
                target.write_bytes(raw)
                cmd = f'{str(flags[:len(mode)] == mode).lower()} (ascii "{salt}") s raw'
                check = f'replay {cmd} {json.dumps(args)}' if flags in ([],mode) else f'compare {cmd}'
                if flags in ([],mode):
                    check += f' && ThorFamily.replay {cmd} {json.dumps(args)}'
                if i >= 2:
                    library = str(flags[:len(mode)] == mode).lower()
                    check += (f' && ThorHandoffProgram.expected {library} {list(digest[:6])} s == some raw'
                              f' && ThorHandoffPrefix.salt {list(digest[:6])} s == ascii "{salt}"')
                defs = (intro+'def s := (include_str "actual.thor").toUTF8.data.toList\n'
                        'def raw := (include_str "actual.odin").toUTF8.data.toList\n')
                if i < 2:
                    script.write_text(defs+f'example : ({check}) = true := by decide +kernel\n')
                    lean(str(script))
                else:
                    script.write_text(defs+f'#eval {check}\n')
                    answer = lean(str(script))
                    test.assertEqual(answer.strip(),'true')
                if i == 0:
                    target.write_bytes(raw.replace(b'4 * x', b'5 * x', 1))
                    with test.assertRaisesRegex(RuntimeError,'(?s)decide.*is false'):
                        lean(str(script))
                    for before,after in [(b'int,true,true',b'int,false,true'), (b'type_site_3_8',b'type_site_3_9'),
                                         (b'return result',b'return x'), (b'@(private="file")',b''),
                                         (b'base:builtin', b'base:changed'), (b'builtin.bool', b'bool'),
                                         (b'builtin.string', b'string'), (b'builtin.rawptr', b'rawptr')]:
                        test.assertIn(before,raw)
                        target.write_bytes(raw.replace(before, after, 1))
                        script.write_text(defs+f'#eval {check}\n')
                        answer = lean(str(script))
                        test.assertEqual(answer.strip(),'false', before)
