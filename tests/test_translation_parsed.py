"""8.13B. Parsed programs, bindings, control flow, publication and readback."""
import itertools
import unittest

from tests.test_translation_frontend import modules
from tests.test_translation_parser import frames
from tools.check_vet_source import kernel


class ParsedExpressions(unittest.TestCase):
    def test_trees_scopes_and_observations(self):
        body = (frames.base.ROOT / 'tests/translation_parsed.lean').read_text(encoding='utf8')
        script = [body, 'open ParsedTests ThorExpressions']
        for first, op, last in itertools.product(('t', 'f'), ('||', '&&'), ('t', 'f', 'stop', 'forever')):
            take = (first == 't') == (op == '&&')
            effects = [first, last] if take else [first]
            log = str(effects).replace("'", '"')
            val = (last if take else first)
            expected = {'t': f'.ok {log} [bit true]', 'f': f'.ok {log} [bit false]',
                        'stop': f'.leave 11 {log}', 'forever': f'.diverge {log}'}[val]
            script.append(f'#guard check "{first} {op} {last}" ({expected})')
        for t, f, cond in itertools.product(('a', 'b'), ('c', 'd'), ('t', 'f')):
            value = t if cond == 't' else f
            for source in (f'{cond} ? {t} : {f}', f'{t} if {cond} else {f}'):
                script.append(f'#guard check "{source}" (.ok ["{cond}","{value}"] [bit false])')
                script.append(f'#guard !(check "{source}" (.ok ["{cond}","{t}","{f}"] [bit false]))')
        with kernel(tuple(modules('ThorParsedProgram'))) as (lean, source):
            source.write_text('\n'.join(script) + '\n', encoding='utf8')
            lean(str(source))


class ParsedBindings(unittest.TestCase):
    def test_selection_and_resolution(self):
        with kernel(tuple(modules('ThorParsedFit'))) as (lean, _):
            lean('tests/translation_parsed_bindings.lean')


class ParsedChecks(unittest.TestCase):
    def test_project_permissions_effects_and_contracts(self):
        with kernel(tuple(modules('ThorParsedMandatory'))) as (lean, _):
            lean('tests/translation_parsed_checks.lean')

    def test_alias_routes_and_exit_coverage(self):
        import json
        path = frames.base.ROOT / 'tests/translation_parsed_checks.lean'
        script = [path.read_text(encoding='utf8').split('#guard')[0]]
        for source, take_slice, action in itertools.product(
                ('make([]int,2)', '[]int{1,2}'), ('', '[:]'),
                ('v[0] = 3', 'x[0] = 3', 'w := v', 'w :> v', '_ = v', 'y := x; y = v')):
            body = f'x := {source}; v :> x{take_slice}; {action}'
            inp = f'(mainText {json.dumps(body)})'
            reject = action in ('v[0] = 3', 'w := v', 'y := x; y = v')
            check = f'reason {inp} == some (.permission,.frozen,0,0)' if reject else f'clean {inp}'
            script.append(f'#guard {check}')
        for a, b in itertools.product(('', 'delete(x); ', 'defer delete(x); '), repeat=2):
            body = 'if b { ' + a + 'return 2 }; ' + b + 'return 1'
            inp = f'(pureText {json.dumps(body)})'
            check = f'clean {inp}' if a and b else f'reason {inp} == some (.ownership,.outstanding,0,0)'
            script.append(f'#guard {check}')
        with kernel(tuple(modules('ThorParsedMandatory'))) as (lean, source):
            source.write_text('\n'.join(script + ['end TestCheck', '']), encoding='utf8')
            lean(str(source))


class ParsedHost(unittest.TestCase):
    def test_project_jobs_materialization_and_cache(self):
        with kernel(tuple(modules('ThorParsedMaterial'))) as (lean, _):
            lean('tests/translation_parsed_host.lean')


class ParsedStorage(unittest.TestCase):
    def test_frames_allocations_and_aliases(self):
        with kernel(tuple(modules('ThorParsedStorage'))) as (lean, _):
            lean('tests/translation_parsed_storage.lean')

    def test_overlapping_writes(self):
        script = ['import ThorParsedStorage', 'open ThorParsedHeap ThorPermitOwners',
                  'def root : ThorRegions.Ref := ⟨0,0,.bytes,0,4,true⟩',
                  'def store (i n : Nat) (x : Int) := Instr.store {root with base := i, size := n} (List.replicate n x)',
                  'def work (i n j m : Nat) := [Instr.act (.acquire 0 .bytes [0,1,2,3] none),store i n 8,store j m 9]',
                  'def vals (ops : List Instr) (native : Bool) := (series native {} ops).bind (fun s => read s root)']
        intervals = [(i, n) for i in range(5) for n in range(5-i)]
        for (i, n), (j, m) in itertools.product(intervals, repeat=2):
            slots = list(range(4))
            slots[i:i+n] = [8] * n
            slots[j:j+m] = [9] * m
            for lowering in ('false', 'true'):
                script.append(f'#guard vals (work {i} {n} {j} {m}) {lowering} == some {slots}')
        with kernel(tuple(modules('ThorParsedStorage'))) as (lean, source):
            source.write_text('\n'.join(script) + '\n', encoding='utf8')
            lean(str(source))


class ParsedControl(unittest.TestCase):
    def test_control_flow_and_unwind(self):
        with kernel(tuple(modules('ThorParsedRegion'))) as (lean, _):
            lean('tests/translation_parsed_control.lean')

    def test_return_and_defer_matrix(self):
        import json
        path = frames.base.ROOT / 'tests/translation_parsed_control.lean'
        script = [path.read_text(encoding='utf8').split('#guard')[0]]
        for first, second, stop, condition in itertools.product(
                ('x+=1', 'x*=2'), ('x+=3', 'x*=5'), (True, False), ('true', 'false')):
            early = 'return x' if stop else 'x+=7'
            body = (f'x:=2; defer {first}; if {condition} {{defer {second}; {early}}}; '
                    'x+=2; return x')
            x = 2
            if condition == 'true':
                if not stop:
                    x += 7
                x = x+3 if second == 'x+=3' else x*5
            if not (stop and condition == 'true'):
                x += 2
                result = x
            else:
                result = 2
            x = x+1 if first == 'x+=1' else x*2
            script.append(f'#guard valueOf {json.dumps(body)} == some ({result},[{result},{x}])')
        with kernel(tuple(modules('ThorParsedRegion'))) as (lean, source):
            source.write_text('\n'.join(script + ['end RegionCheck', '']), encoding='utf8')
            lean(str(source))


class ParsedCalls(unittest.TestCase):
    def test_linked_invocations_and_prefixes(self):
        with kernel(tuple(modules('ThorParsedDispatch'))) as (lean, _):
            lean('tests/translation_parsed_calls.lean')

    def test_formal_order_through_forwarding(self):
        import json
        path = frames.base.ROOT / 'tests/translation_parsed_calls.lean'
        script = [path.read_text(encoding='utf8').split('#guard')[0]]
        for function, named, forward in itertools.product(
                ('inc', 'dbl'), (False, True), (False, True)):
            args = 'f=g,x=y' if named else 'y,g'
            body = (f'relay2 ::proc(y:int,g:proc(int)->int)->int{{return apply({args})}}')
            value = 8 if function == 'inc' else 14
            call = f'relay2(g={function},y=7)' if forward else f'relay2(7,{function})'
            source = json.dumps('return ' + call)
            script.append(f'#guard observe (sample (via ++ "\\n" ++ dbl ++ "\\n" ++ '
                          f'{json.dumps(body)}) {source}) == some [{value}]')
        with kernel(tuple(modules('ThorParsedDispatch'))) as (lean, source):
            source.write_text('\n'.join(script + ['end CallCheck', '']), encoding='utf8')
            lean(str(source))


class ParsedHelpers(unittest.TestCase):
    def test_typed_helpers_and_worker_fallbacks(self):
        with kernel(tuple(modules('ThorParsedHelpers'))) as (lean, _):
            lean('tests/translation_parsed_helpers.lean')


class ParsedPublication(unittest.TestCase):
    def test_required_files_byte_positions_and_origins(self):
        with kernel(tuple(modules('ThorParsedPublication'))) as (lean, _):
            lean('tests/translation_parsed_publication.lean')


class ParsedReadback(unittest.TestCase):
    def test_independent_byte_decoder_and_native_results(self):
        import json
        import subprocess
        import tempfile
        from pathlib import Path
        fixture = 'tests/translation_parsed_readback.lean'
        stem = (frames.base.ROOT / fixture).read_text(encoding='utf8').split('#guard')[0]
        # Extract the exact file under test. The probe code never contains
        # the expected value. Only the separate native harness knows it.
        checks = [('input src', 2), ('forward', 6), ('sample delayed', 1),
                  ('sample "x:>2; y:>x+3; return y*x"', 10),
                  ('sample "a:=[2]int{3,4};return a[1]"', 4),
                  ('sample "a,b:=2,3; a,b=b,a; return a"', 3)]
        script = [stem, '''
def extract (img : Image) := do
  guard (ok img)
  let (_, [(_,_,t)]) ← build img | none
  return bytes t
''']
        script.extend(f'#eval IO.println (toString ((extract ({ex})).getD []))' for ex, _ in checks)
        with kernel(tuple(modules('ThorParsedReadback'))) as (lean, source):
            lean(fixture)
            source.write_text('\n'.join(script + ['end PublicationCheck', '']), encoding='utf8')
            emitted = lean(str(source)).splitlines()
        self.assertEqual(len(emitted), len(checks))
        with tempfile.TemporaryDirectory(prefix='thor-odin-publication-') as tmp:
            out = Path(tmp)
            for line, (case, value) in zip(emitted, checks):
                data = bytes(json.loads(line))
                self.assertIn(b'probe :: proc', data)
                (out / 'main.odin').write_bytes(data)
                (out / 'verify.odin').write_text(
                    'package main\nimport "base:runtime"\n@(init)\ncheck_result :: proc "contextless"() {\n    context = runtime.default_context()\n'
                    f'    got := probe()\n    if got != {value} {{ panic("wrong result") }}\n'
                    '}\n', encoding='utf8')
                for flags in ([], ['-disable-assert'], frames.base.UNCHECKED):
                    with self.subTest(case=case, flags=flags):
                        result = subprocess.run(['odin', 'run', '.', *flags], cwd=tmp,
                                                capture_output=True, text=True, timeout=90)
                        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_helper_operands_and_exact_decoding(self):
        with kernel(tuple(modules('ThorParsedPayload'))) as (lean, _):
            lean('tests/translation_parsed_payload.lean')


class ParsedComposition(unittest.TestCase):
    def test_composition_and_exact_dispatch(self):
        with kernel(tuple(modules('ThorParsedTotal'))) as (lean, _):
            lean('tests/translation_parsed_total.lean')
            # A kernel proof establishes delivery independently of
            # the executable examples.
            evidence = lean('tests/translation_parsed_witness.lean')
            self.assertIn("'DeliveryWitness.exampleDelivery' depends on axioms:", evidence)
            self.assertNotIn('sorryAx', evidence)
            self.assertNotIn('ofReduceBool', evidence)
            # Reuse the same module build for the post-composition audit.
            output = lean('tests/translation_post.lean')
            for name in ('ThorParsedTotal.composition', 'PostCheck.oneSession', 'PostCheck.baseGraph',
                         'PostCheck.receiptSites', 'PostCheck.noSilentApproval', 'PostCheck.recoveredMap'):
                self.assertIn(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]", output)
