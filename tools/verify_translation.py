"""Check local translations, a program, or a supported multi-file Thor project.

The optional --odin input replaces the emitter output (useful for reducing
a discrepancy). It is read as text and never executed. See language-rules.md.
"""
import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from . import translation_artifacts as artifacts, translation_input, translation_whole
    from .translation_certificate import Malformed
    from .translation_interfaces import program_manifest
    from .translation_structure import collect as structure
    from .translation_project import verify as verify_project
    from .translation_program import preflight, verify_program
    from .pass_sites import Reader
    from .check_vet_source import ROOT, kernel
    from .translation_sites import Mismatch, Outside, require
else:
    import translation_whole
    import translation_artifacts as artifacts, translation_input
    from translation_certificate import Malformed
    from translation_interfaces import program_manifest
    from translation_structure import collect as structure
    from translation_project import verify as verify_project
    from translation_program import preflight, verify_program
    from pass_sites import Reader
    from check_vet_source import ROOT, kernel
    from translation_sites import Mismatch, Outside, require


MODELS = (
    'VetAccess',
    'VetSource',
    'VetOwnership',
    'VetGenerations',
    'ThorLower',
    'ThorSemantics',
    'ThorTranslation',
    'ThorExpr',
    'ThorSets',
    'ThorControl',
    'ThorStorage',
    'ThorResolve',
    'ThorPhase',
)


PROGRAM_MODELS = (*MODELS, 'ThorAccounting', 'ThorCore', 'ThorInterfaces', 'ThorProgram')
PROJECT_MODELS = (
    *PROGRAM_MODELS,
    'VetFlow',
    'VetProcedure',
    'VetVerdict',
    'VetReplay',
    'VetStorage',
    'VetFn',
    'ThorHeap',
    'ThorEval',
    'ThorLibrary',
    'ThorNumeric',
    'ThorFields',
    'ThorIdentity',
    'ThorDispatch',
    'ThorNested',
    'ThorCompose',
    'ThorFlow',
    'ThorLink',
    'ThorNames',
    'ThorSafety',
    'ThorParallel',
    'ThorWorkspace',
    'ThorCertificate',
    'ThorInput',
    'ThorOrigins',
)


@dataclass(frozen=True)
class Unit:
    path: Path
    raw: str
    packet: dict
    odin: str
    mode: str = 'normal'

    def read(self):
        return Reader(self.raw, self.packet, self.odin, self.path, self.mode).read()


def extract(compiler, path, candidate=None, *, mode='normal', cache=None, emission_flags=()):
    require(mode in ('required', 'normal', 'aggressive', 'override'), 'unknown evaluation policy')
    # A staged toolchain keeps proofs by the binary and the trusted
    # libraries under THOR_ROOT. Use exactly the root given to Thor.
    home = Path(os.environ.get('THOR_ROOT', ROOT)).resolve()
    flags = ['--comptime=' + mode]
    if cache is not None:
        flags += ['--cache-dir', str(cache.resolve())]
    path = path.resolve()
    require(path.suffix == '.thor' and path.is_file(), 'expected one .thor file')
    raw = path.read_bytes().decode()
    require(raw.isascii(), 'expected ASCII')
    with tempfile.TemporaryDirectory(prefix='thor-translation-') as tmp:

        def invoke(cmd):
            result = subprocess.run(
                [str(compiler), cmd, str(path), '--output-dir', tmp, *flags,
                 *artifacts.command_flags(cmd, emission_flags)],
                env=dict(os.environ, THOR_ROOT=str(home)),
                cwd=tmp,
                capture_output=True,
                text=True,
                timeout=120,
            )
            if result.returncode:
                raise RuntimeError(f'thor {cmd} failed\n{result.stderr or result.stdout}')
            return result.stdout

        packet = json.loads(invoke('ast'))
        # Native package implementations are a trusted boundary. Never
        # discard a second translated unit or an arbitrary user dependency.
        sources = packet['sources']
        require(
            sources
            and Path(sources[0]['path']).resolve() == path
            and all(
                Path(s['path']).resolve() == home / 'runtime/intrinsics/intrinsics.thor'
                or (
                    Path(s['path']).suffix == '.odin'
                    and Path(s['path']).resolve().is_relative_to(home / 'runtime')
                )
                for s in sources[1:]
            ),
            'expected one source unit',
        )
        packet = dict(packet, sources=sources[:1])
        invoke('check')
        if candidate is None:
            outputs = invoke('transpile').strip().splitlines()
            require(len(outputs) == 1, 'expected one generated unit')
            candidate = Path(outputs[0])
        odin = candidate.read_bytes().decode()
        require(raw == path.read_bytes().decode(), 'source changed during extraction')
        return Unit(path, raw, packet, odin, mode)


def replay_script(pairs):
    require(pairs, 'empty translation')
    return 'import ThorPhase\nopen ThorTranslation\n' + ''.join(p.theorem() for p in pairs)


def replay(pairs):
    script = replay_script(pairs)
    with kernel(MODELS) as (lean, file):
        file.write_text(script, encoding='utf-8')
        lean(str(file))


def main():
    default = ROOT / 'rust/target/release' / ('thor-rust.exe' if os.name == 'nt' else 'thor-rust')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path, nargs='?', default=Path('.'))
    parser.add_argument('--project', action='store_true', help='require linked project replay')
    parser.add_argument('--typed', action='store_true', help='check a saved typed production plan with --certificate')
    parser.add_argument('--whole', action='store_true',
                        help='require ThorWhole.sound for a checked host project and its Odin check inputs')
    derivation = parser.add_mutually_exclusive_group()
    derivation.add_argument('--evaluation', action='store_true',
                            help='prove evaluation, stores, control, calls, ownership, contracts and compile-time results for a supported file or package')
    derivation.add_argument('--operands', action='store_true',
                        help='derive scoped operands from a file or package and its Odin output in Lean')
    parser.add_argument('--structure', action='store_true',
                        help='account for source structure only, without claiming a translation proof')
    parser.add_argument('--artifacts', action='store_true',
                        help='check the file graph and source-map partitions only')
    parser.add_argument('--profile', choices=artifacts.PROFILES, help='build flags for --artifacts or fresh --evaluation output')
    parser.add_argument('--target', choices=artifacts.TARGETS, help='target selection for --artifacts')
    parser.add_argument('--compiler', type=Path, default=default)
    parser.add_argument('--certificate', type=Path, metavar='OUTPUT_DIR',
                        help='check a saved host translation (--whole also compares a fresh control index)')
    parser.add_argument('--odin', type=Path, help='check this Odin file or emitted package directory instead of fresh output')
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--program', action='store_true',
                        help='require complete program verification, with no fallback to local replay')
    parser.add_argument(
        '--comptime', choices=('required', 'normal', 'aggressive', 'override'), default='normal'
    )
    args = parser.parse_args()
    report = {'file': str(args.file), 'candidate': str(args.odin) if args.odin else None}
    report['scope'] = 'program' if args.program else 'sites'
    try:
        if args.typed:
            if __package__:
                from . import translation_production
            else:
                import translation_production
            report['scope'] = 'typed'
            report.update(translation_production.verify(args, kernel))
            report.update(status='verified', detail='typed production plan, exact output and control records')
            print(json.dumps(report) if args.json else f'{args.file}: verified by ThorProduction.sound (typed production domain)')
            return 0
        if args.whole:
            report['scope'] = 'whole'
            report.update(translation_whole.verify(args, kernel))
            detail = f"{report['family']}, {len(report['files'])} files, exact Odin check inputs under published assumptions"
            report.update(status='verified', detail=detail)
            print(json.dumps(report) if args.json else f'{args.file}: verified by ThorWhole.sound ({detail})')
            return 0
        if args.operands or args.evaluation:
            report['scope'] = 'evaluation' if args.evaluation else 'operands'
            if args.evaluation:
                require(not (args.profile and args.odin), 'choose fresh profiled emission or a saved Odin candidate')
                report['profile'] = (args.profile or 'checked') if not args.odin else None
            result = translation_input.verify(args, extract, kernel)
            detail = (f"{result['production']} evaluation and stores in the checked assignment model"
                      if args.evaluation else f"{result['production']} typed operands only")
            if result['production'].startswith('structured'):
                report['model'] = 'ThorSteps'
                detail = 'structured expression and control simulation, including every loop prefix'
            elif result['production'].startswith('calls'):
                report['model'] = 'ThorFrames'
                detail = 'resolved scalar calls, specialized callbacks and recursive execution prefixes'
            elif result['production'].startswith('services'):
                report['model'] = 'ThorServices'
                detail = 'generated service, ordered visits and ownership exits under runtime contracts'
            elif result['production'].startswith('comptime'):
                report['model'] = 'ThorFresh'
                detail = 'compile-time demand and exact recomputation, including checked reuse'
            elif result['production'].startswith('contracts'):
                report['model'] = 'ThorStatic'
                detail = 'mandatory checks, contract erasure and caller cleanup in the closed static model'
            elif result['production'].startswith('owners'):
                report['model'] = 'ThorLifetime'
                detail = 'resolved storage lifetimes, live aliases and final cleanup under allocation renaming'
            elif result['production'] == 'expressions':
                report['model'] = 'ThorExprReplay'
                detail = 'exact helper bytes, capture frames and stores in the expression model'
            elif args.evaluation:
                report['model'] = 'ThorEvaluation'
            report.update(**result, status='accounted', detail=detail)
            print(json.dumps(report) if args.json else f'{args.file}: accounted ({detail})')
            return 0
        if args.certificate:
            report['scope'] = 'certificate'
            require(not (args.odin or args.program or args.structure or args.artifacts or args.profile or args.target),
                    'certificate replay requires saved host output and one scope')
            detail = verify_project(args, report, Unit, kernel, PROJECT_MODELS)
            detail += f", {report['certificate']['steps']} control steps"
            if report['certificate']['runtime']:
                detail += f", {report['certificate']['runtime_steps']} runtime steps under library contracts"
            report.update(status='verified', detail=detail)
            print(json.dumps(report) if args.json else f'{args.file}: verified ({detail})')
            return 0
        if args.artifacts:
            report['scope'] = 'artifact inventory'
            require(not args.structure and not args.program and not args.odin,
                    'artifact accounting requires fresh emission and a single scope')
            guard = artifacts.ArtifactInputs()
            result = artifacts.collect(args.compiler, args.file, args.comptime, args.profile or 'checked',
                                       args.target, guard=guard)
            with kernel(PROJECT_MODELS) as engine:
                artifacts.replay_graphs([result], *engine)
                artifacts.replay_partitions([result], *engine)
            guard.check()
            total = sum(f['bytes'] for f in result['files'].values())
            detail = f"{result['active_files']} active files, {total} output bytes, semantic proof pending"
            report.update(**result, status='accounted', detail=detail)
            print(json.dumps(report) if args.json else f'{args.file}: accounted ({detail})')
            return 0
        require(not args.profile and not args.target, '--profile and --target require --artifacts')
        if args.structure:
            report['scope'] = 'structure'
            require(not args.odin and not args.program, 'source structure cannot check a translation')
            result = structure(args.compiler, args.file, args.comptime)
            total = sum(f['bytes'] for f in result['files'].values())
            detail = f"{len(result['files'])} active files, {total} source bytes, semantic proof pending"
            report.update(**result, status='accounted', detail=detail, comptime=args.comptime)
            print(json.dumps(report) if args.json else f'{args.file}: accounted ({detail})')
            return 0
        if args.project:
            require(not args.program, 'choose one verification scope')
            # Prefer the more precise classifier theorem whenever its source
            # grammar applies. Never retry a failed target check in another mode.
            try:
                source = preflight(args.file)
            except Outside:
                detail = verify_project(args, report, Unit, kernel, PROJECT_MODELS)
            else:
                candidate = args.odin
                if candidate and candidate.is_dir():
                    expected = candidate / source.with_suffix('.odin').name
                    if list(candidate.rglob('*.odin')) != [expected]:
                        raise Mismatch('candidate file set differs')
                    candidate = expected
                unit = extract(args.compiler.resolve(), source, candidate, mode=args.comptime)
                parts = verify_program(unit, kernel, PROGRAM_MODELS)
                report['interfaces'] = program_manifest(unit, parts)
                report.update(comptime=args.comptime, theorem='ThorProgram.certify',
                              files={source.name: dict(source_sha256=hashlib.sha256(unit.raw.encode()).hexdigest(),
                                                       odin_sha256=hashlib.sha256(unit.odin.encode()).hexdigest(),
                                                       accounting=parts)},
                              assumptions=['checked input and tokenization', 'pinned type library',
                                           'private scratch context and scalar native primitives',
                                           'common printing behavior'])
                detail = f"1 file, {len(parts['target'])} Odin groups, closed classifier proof"
            report.update(status='verified', detail=detail)
            print(json.dumps(report) if args.json else f'{args.file}: verified ({detail})')
            return 0
        path = preflight(args.file) if args.program else args.file
        unit = extract(args.compiler.resolve(), path, args.odin, mode=args.comptime)
        report['comptime'] = args.comptime
        report['source_sha256'] = hashlib.sha256(unit.raw.encode()).hexdigest()
        report['odin_sha256'] = hashlib.sha256(unit.odin.encode()).hexdigest()
        if args.program:
            parts = verify_program(unit, kernel, PROGRAM_MODELS)
            report['interfaces'] = program_manifest(unit, parts)
            report['accounting'] = parts
            report['claim'] = 'ThorProgram.Verified'
            report['theorem'] = 'ThorProgram.certify'
            report['assumptions'] = ['checked input and tokenization', 'pinned type library',
                                     'private scratch context and scalar native primitives']
            if any(t['role'] == 'print' for t in parts['source']):
                report['assumptions'].append('core:fmt.println')
            code, status = 0, 'verified'
            detail = (f"whole program, {len(parts['source'])} source groups and "
                      f"{len(parts['target'])} Odin groups. Trusted assumptions include "
                      + ', '.join(report['assumptions']))
        else:
            pairs = unit.read()
            replay(pairs)
            report['sites'] = [
                {
                    'rule': p.rule,
                    'model': p.model,
                    'theorems': (['ThorTranslation.validated', 'ThorTranslation.validated_sim']
                                 if p.model == 'ThorTranslation' else [p.model + '.replay']),
                    'offset': p.offset,
                    'span': p.extent,
                    'parent_span': p.parent,
                    'source': p.source,
                    'target': p.target,
                }
                for p in pairs
            ]
            code, status, detail = 0, 'validated', f'{len(pairs)} normalized sites'
    except Malformed as exc:
        code, status, detail = 3, 'malformed', str(exc)
    except subprocess.TimeoutExpired as exc:
        code, status = (4, 'exhausted') if args.whole or args.typed else (3, 'timeout')
        detail = str(exc)
    except Mismatch as exc:
        code, status, detail = 1, 'incorrect' if args.typed else 'mismatch', str(exc)
    except Outside as exc:
        code, status, detail = 2, 'unsupported', str(exc)
    except (MemoryError, RecursionError, translation_whole.Exhausted) as exc:
        code, status, detail = 4, 'exhausted', str(exc) or 'out of memory or recursion limit reached'
    except (OSError, RuntimeError, subprocess.SubprocessError, ValueError) as exc:
        code, status, detail = 3, 'error', str(exc)
        if ((args.whole or args.typed) and not isinstance(exc, translation_whole.CommandFailure) and
                translation_whole.exhausted(detail)):
            code, status = 4, 'exhausted'
    report.update(status=status, detail=detail)
    print(json.dumps(report) if args.json else f'{args.file}: {status} ({detail})')
    return code


if __name__ == '__main__':
    raise SystemExit(main())
