"""Recheck the Lean model, its compiled-in table and optional source fixtures."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if __package__:
    from . import check_vet_source as replay
else:
    import check_vet_source as replay


ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / 'proofs/VetAccess.lean'
TABLE = ROOT / 'rust/src/memory_access.rs'


def lean(*options, model=MODEL):
    if model.stem in ('VetOwnership', 'VetTickets', 'VetVerdict', 'VetWorkers'):
        # Importable alongside VetAccess, which already defines a main.
        dependencies = ('VetOwnership',) if model.stem == 'VetTickets' else ()
        with replay.kernel((*dependencies, model.stem)) as (run, script):
            script.write_text(f'import {model.stem}\ndef main := {model.stem}.emit\n', encoding='utf-8')
            return run('--run', str(script), *options)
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
        ((*replay.OWNERSHIP, 'VetTickets', 'VetChecks', 'VetWorkers'), tuple('VetOwnership.' + rule for rule in (
            'accessible_generation', 'callback_effect', 'all_origins', 'joined_view', 'no_stale', 'exclusive_until_last_use',
            'before_registration', 'after_registration', 'unwind_live',
            'no_double_cleanup', 'unique_cleanup', 'branch', 'loop',
            'rename', 'retire_rename', 'transfer_exact', 'partial_move', 'independent_copy',
            'permission_refinement', 'recursive_rule', 'borrow_step', 'borrow_history',
            'returned_field', 'specialized_alias', 'mutual_rule', 'payload_lifetime',
            'callback_origins', 'interface_preserves_results', 'stale_ticket',
            'checked_refinement', 'specialized_refinement', 'specialize_callback')) + (
            'VetGenerations.allocated', 'VetGenerations.dropped', 'VetGenerations.move_expires_aliases',
            'VetGenerations.path_covered', 'VetGenerations.access_exact',
            'VetGenerations.loan_never_releases', 'VetGenerations.release_expires',
            'VetFlow.return_bypasses', 'VetFlow.defer_order', 'VetFlow.repeat_safe',
            'VetFlow.no_fault', 'VetFlow.clean_exit', 'VetFlow.frame_exact',
            'VetFlow.caller_preserved', 'VetFlow.callee_obligations', 'VetFlow.target_coverage',
            'VetWorkers.recursive_send',
            'VetWorkers.recursive_sync',
            'VetWorkers.unique_fields',
            'VetWorkers.copy_separation',
            'VetWorkers.snapshot_release_once',
            'VetWorkers.active_guard_pins',
            'VetWorkers.partition_end',
            'VetWorkers.partition_step',
            'VetWorkers.partition_disjoint',
            'VetWorkers.unique_lane', 'VetWorkers.partition_covers',
            'VetWorkers.local_view', 'VetWorkers.partition_order_independent',
            'VetWorkers.subrange_exclusive',
            'VetWorkers.scoped_restoration',
            'VetWorkers.enqueue_room',
            'VetWorkers.enqueue_distinct',
            'VetWorkers.dequeue_once',
            'VetWorkers.no_empty_receive',
            'VetWorkers.close_empty',
            'VetWorkers.cancel_excludes_delivery',
            'VetWorkers.fetch_order',
            'VetWorkers.atomic_conditional',
            'VetWorkers.range_table',
            'VetWorkers.queue_invariant',
            'VetWorkers.replay_authority', 'VetWorkers.allows_iff', 'VetWorkers.projection_exact',
            'VetWorkers.schedule_safe', 'VetWorkers.completed_fifo',
            'VetWorkers.exclude', 'VetWorkers.no_transfer', 'VetWorkers.ready',
            'VetWorkers.start_safe', 'VetWorkers.close_safe', 'VetWorkers.split_disjoint',
            'VetWorkers.all_readers', 'VetWorkers.other_survives', 'VetWorkers.retire',
            'VetWorkers.join_once', 'VetWorkers.no_early_join', 'VetWorkers.preserves',
            'VetWorkers.no_revival', 'VetWorkers.final_release', 'VetWorkers.accumulated',
            'VetTickets.initial_valid', 'VetTickets.corresponds', 'VetTickets.account',
            'VetTickets.no_resurrection', 'VetTickets.copied_ticket_closes_once',
            'VetTickets.owner_present', 'VetTickets.library_guards', 'VetTickets.destroy_exact',
            'VetVerdict.safe_exact', 'VetVerdict.unsafe_exact', 'VetVerdict.exhausted',
            'VetVerdict.discharge_exact', 'VetReplay.verified')),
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


def check_ownership(exe):
    """Compare the normalized Lean loan model with ordinary contract checks."""
    rows = lean('--samples', model=MODEL.with_name('VetOwnership.lean')).splitlines()
    if len(rows) != 48 or len(set(rows)) != 48:
        sys.exit('Expected 48 distinct ownership samples.')
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix='thor-ownership-') as tmp:
        source = Path(tmp, 'main.thor')
        for row in rows:
            i, old, incoming, later, release, expected = row.split()
            target = 'abc'[int(i)]
            permission = 'exclusive' if old == 'true' else 'read'
            access = 'exclusive' if incoming == 'true' else 'read'
            read = '_ = v[0]'
            change = f'visit({target})'
            cleanup = [f'delete({name})' for name in 'abc']
            if release == 'true':
                change += '\n    ' + cleanup.pop(int(i))
            order = [change, read] if later == 'true' else [read, change]
            actions = '\n    '.join(order + cleanup)
            program = f"""package main
@(contract={{.{permission}(x), .{permission}(y), .return_view(x, y)}})
pick :: proc(x, y: []int, left: bool) -> []int {{
    if left {{ return x }}
    return y
}}
@(contract={{.{access}(xs)}})
visit :: proc(xs: []int) {{ _ = xs[0] }}
main :: proc() {{
    a := make([]int, 2)
    b := make([]int, 2)
    c := make([]int, 2)
    v := pick(a, b, len(a) == 2)
    {actions}
}}
"""
            source.write_text(program, encoding='ascii')
            run = subprocess.run([exe, 'check', source, '-file', '--output-dir', Path(tmp, 'out')],
                                 capture_output=True, text=True, timeout=60)
            if ((expected == 'true') != (run.returncode == 0)
                    or run.returncode and ('contract:' not in run.stderr or 'v[0]' not in run.stderr)):
                sys.exit(f'Ownership disagreement {row}\n{program}\n{run.stderr}')
            counts[expected] += 1
    print(f'All {sum(counts.values())} ownership samples agree with Lean. {dict(counts)}')


def check_composition(exe):
    """Run only compiler checks, including cases Lean predicts must fail."""
    model = MODEL.with_name('VetOwnership.lean')
    fields = lean('--fields', model=model).splitlines()
    callbacks = lean('--callbacks', model=model).splitlines()
    projections = lean('--projections', model=model).splitlines()
    for cases, size in [(fields, 32), (callbacks, 9), (projections, 36)]:
        if len(cases) != size or len(set(cases)) != size:
            sys.exit(f'Expected {size} distinct composition cases.')
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix='thor-compose-') as tmp:
        source = Path(tmp, 'main.thor')

        def compare(program, row, diagnostic):
            source.write_text(program, encoding='ascii')
            run = subprocess.run([exe, 'check', source, '-file', '--output-dir', Path(tmp, 'out')],
                                 capture_output=True, text=True, timeout=60)
            expected = row.split()[-1]
            if ((expected == 'true') != (run.returncode == 0)
                    or run.returncode and ('contract:' not in run.stderr or diagnostic not in run.stderr)):
                sys.exit(f'Composition disagreement {row}\n{program}\n{run.stderr}')
            counts[expected] += 1

        for row in fields:
            moved, field, alias, replace, clone, _ = row.split()
            gone, live = 'ab'[int(moved)], 'ba'[int(moved)]
            read = ('old' if alias == 'true' else 'p') + '.' + 'ab'[int(field)]
            actions = ['old:=p'] if alias == 'true' and clone == 'false' else []
            if clone == 'true':
                actions += [f'independent:=slice.clone(p.{"ab"[int(field)]})']
                read = 'independent'
            actions.append('discard_part(p)')
            if replace == 'true':
                actions.append(f'p.{gone}=make([]int,3)')
            actions += [f'_= {read}[0]', f'delete(p.{live})']
            if replace == 'true':
                actions.append(f'delete(p.{gone})')
            if clone == 'true':
                actions.append('delete(independent)')
            body = '\n    '.join(actions)
            imports = 'import "core:slice"' if clone == 'true' else ''
            compare(f"""package main
{imports}
Pair :: struct {{ a, b: []int }}
@(contract={{.consume(p.{gone}), .read(p.{live})}})
discard_part :: proc(p: Pair) {{ delete(p.{gone}) }}
main :: proc() {{
    p:=Pair{{a=make([]int,2), b=make([]int,2)}}
    {body}
}}
""", row, 'live owner')

        permissions = ['read', 'write', 'exclusive']
        for row in callbacks:
            expected, actual, _ = row.split()
            body = '_=xs[0]' if actual == '0' else 'xs[0]=5'
            compare(f"""package main
@(contract={{.{permissions[int(expected)]}(xs)}})
Visit :: proc(xs: []int)
@(contract={{.{permissions[int(actual)]}(xs)}})
visit :: proc(xs: []int) {{ {body} }}
invoke :: proc(a: []int, f: Visit) {{ f(a) }}
main :: proc() {{
    data:=make([]int,1)
    invoke(data, visit)
    delete(data)
}}
""", row, 'Callback ownership')
        for row in projections:
            choice, released, copied, owned, _ = row.split()
            field = 'fresh' if owned == 'true' else 'view'
            sources = ['p.a','p.b','p.a,p.b'][int(choice)]
            actual = 'p.b' if choice == '1' else 'p.a'
            alias = 'alias:=result' if copied == 'true' else ''
            ref = 'alias' if copied == 'true' else 'result'
            owners = ['pair.a', 'pair.b', 'result.fresh']
            early = owners.pop(int(released))
            compare(f"""package main
Pair :: struct {{a,b:[]int}}
Result :: struct {{view,fresh:[]int}}
@(contract={{.read(p.a),.read(p.b),.return_view(r.view,{sources}),.return_owned(r.fresh)}})
Reader :: proc(p:Pair)->(r:Result)
target :: proc(p:Pair)->(r:Result) {{return Result{{view={actual}[:],fresh=make([]int,1)}}}}
via :: proc(p:Pair, read:Reader)->(r:Result) {{return read(p)}}
main :: proc(){{
    pair:=Pair{{a=make([]int,2),b=make([]int,2)}}
    result:=via(pair,target)
    {alias}
    delete({early})
    _={ref}.{field}[0]
    delete({owners[0]})
    delete({owners[1]})
}}
""", row, 'live owner')
    print(f'All {sum(counts.values())} composition cases agree with Lean. {dict(counts)}')


def check_cleanup(exe):
    """Compare both exits of a loop body with the modeled cleanup stack."""
    rows = lean('--cleanup', model=MODEL.with_name('VetOwnership.lean')).splitlines()
    if len(rows) != 12 or len(set(rows)) != 12:
        sys.exit('Expected 12 distinct cleanup schedules.')
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix='thor-cleanup-') as tmp:
        source = Path(tmp, 'main.thor')
        for row in rows:
            before, later, manual, expected = row.split()
            for edge in ('continue', 'break', 'return'):
                program = f"""package main
@(contract={{.return_owned}})
fresh :: proc() -> []int {{ return make([]int, 1) }}
main :: proc() {{
    for i in 0..<10 {{
        a := fresh()
        alias := a
        {'defer delete(a)' if before == 'true' else ''}
        if i == 2 {{ {'delete(alias); ' * int(manual)}{edge} }}
        {'defer delete(alias)' if later == 'true' else ''}
    }}
}}
"""
                source.write_text(program, encoding='ascii')
                run = subprocess.run([exe, 'check', source, '-file', '--output-dir', Path(tmp, 'out')],
                                     capture_output=True, text=True, timeout=60)
                if ((expected == 'true') != (run.returncode == 0)
                        or run.returncode and 'contract:' not in run.stderr):
                    sys.exit(f'Cleanup disagreement {row} {edge}\n{program}\n{run.stderr}')
                counts[expected] += 1
    print(f'All {sum(counts.values())} cleanup samples agree with Lean. {dict(counts)}')


def worker_projection(args):
    """Probe facts via actual competing operations, without compiler instrumentation."""
    op, root, active_write, joined = args
    active = 'write' if active_write == 'true' else 'read'
    finishing = 'w.wait(peer)'
    submit = f'job:=w.{op}(input,inspect)'
    finish = 'w.wait(job)'
    prepare = ''
    if op == 'send':
        prepare = 'ch:=w.message(Pair); job:=w.listen(ch,inspect)'
        submit, finish = 'w.send(ch,input)', 'out:=w.join(job)'
    elif op == 'submit':
        prepare = 'q:=w.queue(Pair,1)'
        submit, finish = 'w.submit(q,input,inspect)', 'out:=w.receive(q);w.close(q)'
    elif op == 'spawn':
        finish = 'out:=w.join(job)'
    release = ('delete(a);delete(b)' if op in ('read','write')
               else 'delete(out.left.data);delete(out.right)')
    return f"""package main
import w "thor:workers"
Item :: struct($T:typeid) {{data:[]T}}
Pair :: struct {{left:Item(int),right:[]int}}
inspect :: proc(p:Pair) {{_=p.left.data[0]}}
peek :: proc(xs:[]int) {{_=xs[0]}}
main :: proc() {{
    a:=make([]int,1); b:=make([]int,1); c:=make([]int,1)
    p:=Pair{{right=b,left=Item(int){{data=a}}}}
    input:=p
    source:={'abc'[int(root)]}[:]
    peer:=w.{active}(source,peek)
    {finishing if joined == 'true' else ''}
    {prepare}
    {submit}
    {finish}
    {finishing if joined == 'false' else ''}
    {release};delete(c)
}}
""", submit


def worker_action(args):
    share, mutates, nested, right = (arg == 'true' for arg in args)
    mode = 'read' if share else 'write'
    effect = 'xs[0]+=1' if mutates else '_=xs[0]'
    field = 'right' if right else 'left'
    job = 'write' if mutates else 'read'
    body = f'j:=w.{job}(p.{field},helper);defer w.wait(j)' if nested else f'helper(p.{field})'
    return f"""package main
import w "thor:workers"
Pair :: struct {{ left,right: []int }}
helper :: proc(xs:[]int) {{{effect}}}
action :: proc(p:Pair) {{{body}}}
main :: proc() {{
    p:=Pair{{make([]int,1),make([]int,1)}}
    worker:=w.{mode}(p,action)
    w.wait(worker)
    delete(p.left);delete(p.right)
}}
""", 'worker:=w.'


def worker_parent(args):
    same, first, last, write = (arg == 'true' for arg in args)
    use = 'alias[0]+=1' if write else '_=alias[0]'
    return f"""package main
import w "thor:workers"
peek :: proc(xs:[]int) {{_=xs[0]}}
main :: proc() {{
    a:=make([]int,1);b:=make([]int,1)
    alias:=a[:]
    one:=w.read(a,peek)
    two:=w.read({'alias' if same else 'b'},peek)
    ticket:=one
    {'w.wait(ticket)' if first else ''}
    {'w.wait(two)' if last else ''}
    {use}
    {'' if last else 'w.wait(two)'}
    {'' if first else 'w.wait(ticket)'}
    delete(a);delete(b)
}}
""", use


def check_workers(exe):
    """Compare Lean's flattened payloads and intervals with full source checks."""
    rows = lean('--workers', model=MODEL.with_name('VetWorkers.lean')).splitlines()
    sizes = Counter(row.split()[0] for row in rows)
    if len(rows) != len(set(rows)) or sizes != dict(read=8, write=8, spawn=8, range=16,
                                                   project=60, action=16, parent=16):
        sys.exit(f'Unexpected worker proof inventory: {sizes}')
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix='thor-worker-proof-') as tmp:
        source = Path(tmp, 'main.thor')
        for row in rows:
            operation, *args, expected = row.split()
            marker = 'second:=w.' if operation == 'range' else 'job:=w.'
            if operation == 'project':
                program, marker = worker_projection(args)
            elif operation == 'action':
                program, marker = worker_action(args)
            elif operation == 'parent':
                program, marker = worker_parent(args)
            elif operation == 'range':
                a, b = map(int, args)
                program = f"""package main
import w "thor:workers"
edit :: proc(xs:[]int) {{xs[0]+=1}}
main :: proc() {{
    a:=make([]int,5)
    alias:=a
    first:=w.write_range(a,{a},{a+2},edit)
    second:=w.write_range(alias,{b},{b+2},edit)
    w.wait(second)
    w.wait(first)
    delete(a)
}}
"""
            else:
                same, view, stale = (arg == 'true' for arg in args)
                cleanup = ('out:=w.join(job);delete(out.left.data);delete(out.right)'
                           if operation == 'spawn' else
                           'w.wait(job);delete(a);delete(b)')
                program = f"""package main
import w "thor:workers"
Item :: struct($T:typeid) {{data:[]T}}
Pair :: struct {{left:Item(int),right:[]int}}
inspect :: proc(p:Pair) {{_=p.right[0]}}
main :: proc() {{
    a:=make([]int,1)
    b:=make([]int,1)
    p:=Pair{{Item(int){{{'a[:]' if view else 'a'}}},{'a' if same else 'b'}}}
    {'delete(a)' if stale else ''}
    job:=w.{operation}(p,inspect)
    {cleanup}
}}
"""
            source.write_text(program, encoding='ascii')
            run = subprocess.run([exe, 'check', source, '-file', '-json-errors',
                                  '--output-dir', Path(tmp, 'out')],
                                 capture_output=True, text=True, timeout=60)
            if (expected == 'true') != (run.returncode == 0):
                sys.exit(f'Worker disagreement {row}\n{program}\n{run.stderr}')
            if run.returncode:
                # A later cleanup error cannot stand in for rejecting the
                # submission. Require the first diagnostic at the actual call.
                line = program[:program.index(marker)].count('\n') + 1
                error = json.loads(run.stderr)['errors'][0]
                if error['pos']['line'] != line or 'contract:' not in error['msgs'][0]:
                    sys.exit(f'Wrong worker rejection {row}\n{program}\n{error}')
            counts[expected] += 1
    print(f'All {sum(counts.values())} worker cases agree with Lean. {dict(counts)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--write', action='store_true',
                        help='replace generated Rust and Odin decisions only after a successful proof check')
    action.add_argument('--compiler', type=Path, help='also compare the specified Thor build with Lean')
    args = parser.parse_args()
    tables = [(TABLE, lean()),
              (TABLE.with_name('memory_ownership_rules.rs'), lean(model=MODEL.with_name('VetOwnership.lean'))),
              (TABLE.with_name('memory_decision.rs'), lean(model=MODEL.with_name('VetVerdict.lean'))),
              (TABLE.with_name('memory_worker_rules.rs'), lean(model=MODEL.with_name('VetWorkers.lean'))),
              (ROOT/'runtime/shared/permissions.odin', lean(model=MODEL.with_name('VetTickets.lean')))]
    for path, table in tables:
        if not table.startswith(('// Generated by lean ', '// Generated by tools/check_vet_proof.py ')):
            sys.exit(table)
    check_models()
    for path, table in tables:
        if args.write:
            path.write_bytes(table.encode('utf-8'))
        if path.read_text(encoding='utf-8') != table:
            sys.exit(f'{path.name} differs from the proof. Review the model and rerun with --write.')
    print('Lean proofs passed. All four generated Rust tables match. Generated Odin guards match.')
    if args.compiler:
        check_programs(args.compiler.resolve(strict=True))
        check_ownership(args.compiler.resolve(strict=True))
        check_cleanup(args.compiler.resolve(strict=True))
        check_composition(args.compiler.resolve(strict=True))
        check_workers(args.compiler.resolve(strict=True))
    print('Structured buffer proofs passed.')


if __name__ == '__main__':
    main()
