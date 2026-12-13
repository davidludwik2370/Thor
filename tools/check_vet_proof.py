"""Recheck the Lean model, its compiled-in table and optional source fixtures."""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

if __package__:
    from . import check_vet_source as replay
else:
    import check_vet_source as replay


ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / 'proofs/VetAccess.lean'
TABLE = ROOT / 'rust/src/memory_access.rs'


def lean(*options, model=MODEL):
    try:
        result = subprocess.run(['lean', '-DwarningAsError=true', '--run', str(model), *options],
                                cwd=ROOT, stdout=subprocess.PIPE, text=True, encoding='utf-8')
    except FileNotFoundError:
        sys.exit('This check requires Lean 4 on PATH. Ordinary builds use the checked-in table.')
    if result.returncode or not result.stdout:
        sys.exit(result.stdout or 'Lean failed to check the model.')
    return result.stdout


def check_models():
    # A theorem may compile even if it depends on an unproved assumption.
    # Inspect transitive dependencies of the claims used in certificates.
    groups = [
        (('VetVerdict',), ('VetVerdict.safe_exact', 'VetVerdict.unsafe_exact',
                          'VetVerdict.exhausted', 'VetVerdict.discharge_exact')),
        ((*replay.FUNCTIONS, 'ThorLower'),
         ('VetSource.safe_of_check', 'VetSource.clean_of_check', 'VetSource.walk_checks',
          'VetStorage.grow_alias', 'VetStorage.byte_range', 'VetFn.scoped_floor',
          'VetFn.safe_for_all_callers', 'VetFn.complete', 'VetFn.graph_floor',
          'VetFn.dispatch', 'VetFn.callback_coverage', 'VetFn.forwarded_coverage',
          'VetFn.postcondition', 'VetFn.resume_parent', 'VetFn.import_result', 'VetFn.import_scalar',
          'ThorLower.preserves')),
    ]
    for models, claims in groups:
        with replay.kernel(models) as (check, script):
            source = ''.join(f'import {name}\n' for name in models)
            source += ''.join(f'#print axioms {name}\n' for name in claims)
            script.write_text(source, encoding='utf-8')
            output = check(str(script))
            for name in claims:
                match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^]]*)\]", output)
                if not match:
                    if f"'{name}' does not depend on any axioms" in output:
                        continue
                    sys.exit(f'Cannot inspect proof of {name}: {output}')
                extra = set(match[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}
                if extra:
                    sys.exit(f'{name} depends on additional assumptions: {sorted(extra)}')


def check_programs(exe):
    # Never run a negative control. Compare membership in the certified set.
    # The regular source tests also check the distinction between an unsafe
    # witness and an inconclusive proof, including precise diagnostic spans.
    plans = lean('--fixtures').splitlines()
    if len(set(plans)) != 40 or len(plans) != 40:
        sys.exit('Expected 40 distinct plans from VetAccess.fixtures.')
    counts = Counter()
    cases = []
    expected = []
    for element in ('int', 'u8'):
        for row in plans:
            certified, body = row.split('\t')
            if certified not in ('true', 'false'):
                sys.exit(f'Unknown model result {row!r}')
            program = f'''package main
main :: proc() {{
    x0 := make([]{element}, 4) or_panic
    x1 := make([]{element}, 4) or_panic
    {body.strip()}
}}
'''
            case = replay.extract(exe, program.encode('ascii'))
            verdict = case.verdict['verdict']
            if (verdict not in ('safe', 'unsafe', 'undetermined')
                    or (certified == 'true') != (verdict == 'safe')):
                sys.exit(f'Lean certified={certified}, vet={verdict}\n{program}\n{case.verdict}')
            counts[verdict] += 1
            cases.append(case)
            expected.append(certified == 'true')
    # The original plan knows allocation identities. The second checker
    # reconstructs them independently from the syntax of the actual file.
    _, checked = replay.prove(cases)
    for case, want, (access, cleanup) in zip(cases, expected, checked, strict=True):
        if access != want or cleanup != want:
            sys.exit(f'Plan certified={want}, source access={access}, cleanup={cleanup}\n{case.term}')
    print(f'All {sum(counts.values())} safe/non-safe classifications agree with Lean. {dict(counts)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--write', action='store_true',
                        help='replace the Rust table only after a successful proof check')
    action.add_argument('--compiler', type=Path, help='also compare the specified Thor build with Lean')
    args = parser.parse_args()
    tables = [(TABLE, lean()),
              (TABLE.with_name('memory_decision.rs'), lean(model=MODEL.with_name('VetVerdict.lean')))]
    for path, table in tables:
        if not table.startswith('// Generated by lean '):
            sys.exit(table)
    check_models()
    for path, table in tables:
        if args.write:
            path.write_bytes(table.encode('utf-8'))
        if path.read_text(encoding='utf-8') != table:
            sys.exit(f'{path.name} differs from the proof. Review the model and rerun with --write.')
    print('Lean proofs passed. Both generated Rust tables match.')
    if args.compiler:
        check_programs(args.compiler.resolve(strict=True))
    print('Structured buffer proofs passed.')


if __name__ == '__main__':
    main()
