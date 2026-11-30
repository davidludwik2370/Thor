"""Finite oracle for cleanup registration, named result selection and early exit."""
import itertools
import json
from pathlib import Path
import unittest

from tests import test_rust_compiler as native


# Names denote local slice headers. Deferred code reads them at scope exit.
ACTIONS = ('skip', 'out=a', 'out=b', 'delete(a)', 'delete(b)', 'delete(out)')


def unwind(owner, registrations):
    released = {}
    duplicates = []
    for action, site in reversed(registrations):
        if action.startswith('delete'):
            name = action[7:-1]
            backing = owner if name == 'out' else name
            if backing in released:
                duplicates.append((site, released[backing]))
            else:
                released[backing] = site
        elif action.startswith('out='):
            owner = action[-1]
    return owner, duplicates, released.get(owner), {'a', 'b'} - {owner} - released.keys()


def static_cases():
    for outer, inner, late in itertools.product(ACTIONS, repeat=3):
        for explicit in (False, True):
            yield ('explicit' if explicit else 'bare'), outer, inner, late
    for outer, late in itertools.product(ACTIONS, repeat=2):
        yield 'or_return', outer, 'skip', late


def fixture(index, case):
    form, outer, inner, late = case
    lines = []
    expected = {}
    sites = {}
    leaks = set()

    def emit(code, tag=None):
        if tag:
            sites[tag] = len(lines)
        lines.append(code)

    def register(action, site, indent='    '):
        if action != 'skip':
            emit(indent + 'defer ' + action, site)

    def expect(owner, registrations, exit_site):
        _, duplicates, cleanup, outstanding = unwind(owner, registrations)
        leaks.update(outstanding)
        for repeat, previous in duplicates:
            causes, _ = expected.setdefault(sites[repeat], (set(), 'double'))
            causes.add(sites[previous])
        if cleanup:
            expected[sites[exit_site]] = ({sites[cleanup]}, 'out')

    emit(f'case_{index} :: fn(flag:bool)->(out:[]int, ok:bool) {{')
    emit('    a:=make([]int,2); b:=make([]int,3); out=a')
    register(outer, 'outer')
    if form == 'or_return':
        emit('    _n := gate(flag) or_return', 'early')
    else:
        emit('    if flag {')
        register(inner, 'inner', '        ')
        emit('        /* 😀 */ ' + ('return a,false' if form == 'explicit' else 'return'), 'early')
        emit('    }')
    expect('a', [(outer, 'outer'), (inner, 'inner')], 'early')
    emit('    out=b; ok=true')
    register(late, 'late')
    emit('    /* 😀 */ ' + ('return b,true' if form == 'explicit' else 'return'), 'final')
    expect('b', [(outer, 'outer'), (late, 'late')], 'final')
    emit('}')
    return lines, expected, leaks


PRELUDE = ['package main', 'gate::fn(ok:bool)->(int,bool){return 1,ok}', 'main::proc(){}']


def shared_return_case(index, choices):
    # Each branch chooses its result and its cleanup independently.
    yes, free_yes, no, free_no = choices
    body = [f'join_{index}::fn(flag:bool)->(out:[]int){{',
            '    x:=make([]int,1)',
            '    y:=make([]int,2)',
            '    if flag {',
            f'        out={yes}',
            f'        /* 🧹 */ defer delete({free_yes})',
            '    } else {',
            f'        out={no}',
            f'        /* 🧹 */ defer delete({free_no})',
            '    }',
            '    /* 😀 */ return', '}']
    # Each possible witness pairs a reached release with its own allocation.
    witnesses = {(row, 1 if owner == 'x' else 2)
                 for owner, freed, row in ((yes, free_yes, 5), (no, free_no, 8))
                 if owner == freed}
    return body, witnesses


class DeferredExitTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def test_bounded_static_exits(self):
        # Check safe batches independently: errors in a rejected function can
        # stop native checking before Odin validates another function's code.
        cases = [fixture(index, case) for index, case in enumerate(static_cases())]
        self.assertEqual(len(cases), 468)
        for rejecting in (False, True):
            group = (case for case in cases if bool(case[1] or case[2]) == rejecting)
            while batch := list(itertools.islice(group, 24)):
                lines = PRELUDE.copy()
                expected = {}
                expected_leaks = set()
                for body, findings, leaks in batch:
                    start = len(lines)
                    expected.update({start + row: ({start + c for c in causes}, kind)
                                     for row, (causes, kind) in findings.items()})
                    expected_leaks.update((start + 1, owner) for owner in leaks)
                    lines.extend(body)
                self.source.write_text('\n'.join(lines) + '\n')
                result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
                self.assertEqual(result.returncode, int(rejecting), result.stderr[:2500])
                findings = json.loads(result.stderr)['errors'] if result.stderr.strip() else []
                observed = set()
                observed_leaks = set()
                for error in findings:
                    row = error['pos']['line'] - 1
                    if error.get('code') == 'thor/fn-owner-cleanup':
                        observed_leaks.add((row, lines[row][error['pos']['column'] - 1]))
                        continue
                    self.assertEqual(error.get('code'), 'thor/fn-safety', error)
                    self.assertEqual(Path(error['pos']['file']), self.source)
                    self.assertIn(row, expected, (lines[row], error))
                    possible_causes, kind = expected[row]
                    message = ' '.join(error['msgs'])
                    phrase = "cannot return result 'out'" if kind == 'out' else 'before this cleanup'
                    self.assertIn(phrase, message, error)
                    if kind == 'out' and 'or_return' not in lines[row]:
                        offset = len(('\n'.join(lines[:row]) + '\n' +
                                      lines[row][:lines[row].index('return')]).encode())
                        self.assertEqual(error['pos']['offset'], offset, error)
                    # A common outer defer can run after different inner releases
                    # on the two paths. Both are valid related cleanup locations.
                    causes = {note['pos']['line'] - 1 for note in error.get('related', [])
                              if 'cleanup released' in note['message']}
                    self.assertEqual(len(causes), 1, error)
                    self.assertTrue(causes <= possible_causes, error)
                    observed.add(row)
                self.assertEqual(observed_leaks, expected_leaks)
                self.assertEqual(observed, set(expected),
                                 [lines[i] for i in set(expected) - observed])

    def test_common_return_after_independent_branch_cleanups(self):
        groups = {False: [], True: []}
        for index, choices in enumerate(itertools.product('xy', repeat=4)):
            body, witnesses = shared_return_case(index, choices)
            groups[bool(witnesses)].append((index, choices, body, witnesses))
        self.assertEqual([len(groups[False]), len(groups[True])], [4, 12])
        for rejecting, cases in groups.items():
            lines = PRELUDE[:2]
            expected = {}
            for index, choices, body, witnesses in cases:
                start = len(lines)
                if witnesses:
                    expected[start + 11] = {(start + release + 1, start + origin + 1)
                                            for release, origin in witnesses}
                lines.extend(body)
            lines.append('main::proc(){')
            if not rejecting:
                for index, (yes, _, no, _), _, _ in cases:
                    for flag, owner in [('true', yes), ('false', no)]:
                        lines.append(f'{{v:=join_{index}({flag}); '
                                     f'if len(v)!={1 if owner == "x" else 2} {{panic("owner")}}; '
                                     'delete(v)}')
            self.source.write_text('\n'.join([*lines, '}']))
            if not rejecting:
                for flags in ([], ['-disable-assert'], native.UNCHECKED):
                    result = self.invoke('rust', flags=['--comptime=required', *flags])
                    self.assertEqual(result.returncode, 0, result.stderr)
                continue
            result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
            self.assertEqual(result.returncode, 1, result.stderr)
            findings = json.loads(result.stderr)['errors']
            findings = [e for e in findings if e.get('code') != 'thor/fn-owner-cleanup']
            self.assertEqual({e['pos']['line'] for e in findings}, set(expected))
            for error in findings:
                self.assertEqual(error['code'], 'thor/fn-safety', error)
                self.assertIn("cannot return result 'out'", error['msgs'][0])
                notes = {n['message']: n['pos']['line'] for n in error['related']}
                self.assertIn((notes['This cleanup released the storage.'],
                               notes['This storage originated here.']),
                              expected[error['pos']['line']])

    def test_shared_return_through_a_slot_alias_and_outer_defer(self):
        program = """package main
pick::fn(flag:bool, n:$T)->(out:[]T){
    a:=make([]T,1);b:=make([]T,2)
    slot:=&out
    if flag {slot^=a;defer delete(b)} else {slot^=b;defer delete(a)}
    out[0]=n
    return
}
size::fn(flag:bool)->int{v:=pick(flag,7);defer delete(v);len(v)+v[0]}
main::proc(){
    if size(true)!=8 || size(false)!=9 {panic("runtime owner")}
    a :: #run size(true)
    b :: #run size(false)
    if a!=8 || b!=9 {panic("compile-time owner")}
}
"""
        self.source.write_text(program)
        result = self.invoke('rust', flags=['--comptime=required'])
        self.assertEqual(result.returncode, 0, result.stderr)
        # An outer defer may override the slot after a branch's release.
        # The false arm freed a, so restoring its header at return is invalid.
        self.source.write_text(program.replace('slot:=&out', 'slot:=&out; defer out=a')
                               .split('size::')[0] + 'main::proc(){v:=pick(false,7);delete(v)}')
        result = self.invoke('rust', 'check', flags=['-json-errors'])
        self.assertEqual(result.returncode, 1, result.stderr)
        errors = json.loads(result.stderr)['errors']
        self.assertTrue(any(e.get('code') == 'thor/fn-safety'
                            and "cannot return result 'out'" in e['msgs'][0] for e in errors), errors)

    def test_shared_return_widening_keeps_every_switch_arm(self):
        # A three-way switch exceeds the limit of two independent alternatives.
        # Move the sole bad release through every position, especially the last.
        for bad in range(3):
            lines = ['package main', 'pick::fn(n:int)->(out:[]int){',
                     'a:=make([]int,1);b:=make([]int,2);c:=make([]int,3)', 'switch n {']
            for i, owner in enumerate('abc'):
                freed = owner if i == bad else 'abc'[(i + 1) % 3]
                case = f'case {i}' if i < 2 else 'case'
                lines.append(f'{case}: out={owner};defer delete({freed})')
            self.source.write_text('\n'.join([*lines, '}', 'return', '}', 'main::proc(){}']))
            result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
            self.assertEqual(result.returncode, 1, result.stderr)
            errors = json.loads(result.stderr)['errors']
            errors = [e for e in errors if e.get('code') != 'thor/fn-owner-cleanup']
            self.assertTrue(errors)
            for error in errors:
                self.assertEqual(error['pos']['line'], 9, error)
                self.assertIn(error.get('code'), ('thor/fn-safety', 'thor/fn-safety-unverified'))

    def test_or_return_in_initializers_assignments_and_statements(self):
        # Success overwrites out with b. Failure exits immediately with a.
        # In the rejected version only the failure path promotes released data.
        forms = ['if n:=gate(flag) or_return; n>0 {_=n}',
                 'switch n:=gate(flag) or_return; n {case 1:}',
                 'for n:=gate(flag) or_return; n<1; n+=1 {}',
                 'for n:=0; n<1; n=gate(flag) or_return {}',
                 'n:=0; n=gate(flag) or_return; _=n',
                 'n:=((gate(flag)) or_return); _=n',
                 'status(flag) or_return']
        for release in (False, True):
            lines = PRELUDE[:2] + ['status::fn(v:bool)->bool{v}']
            sites = set()
            for i, form in enumerate(forms):
                lines += [f'pick_{i}::fn(flag:bool)->(out:[]int,ok:bool) {{',
                          '    a:=make([]int,2); out=a']
                if release:
                    lines.append('    defer delete(a)')
                lines.append('    /* 😀 */ ' + form)
                sites.add(len(lines))
                lines.extend([('' if release else '    delete(a); ') + 'out=make([]int,3); ok=true; return', '}'])
            lines.append('main::proc(){')
            for i in range(len(forms)):
                lines.append(f'{{ a,first:=pick_{i}(false); b,second:=pick_{i}(true); '
                             'if len(a)!=2 || first || len(b)!=3 || !second {panic("wrong exit")}; '
                             'delete(a);delete(b) }')
            self.source.write_text('\n'.join([*lines, '}']))
            if not release:
                for flags in ([], ['-disable-assert'], native.UNCHECKED):
                    result = self.invoke('rust', flags=['--comptime=required', *flags])
                    self.assertEqual(result.returncode, 0, result.stderr)
                continue
            result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
            self.assertEqual(result.returncode, 1)
            errors = json.loads(result.stderr)['errors']
            self.assertEqual({e['pos']['line'] for e in errors}, sites, errors)
            data = self.source.read_bytes()
            for error in errors:
                self.assertEqual(error.get('code'), 'thor/fn-safety', error)
                self.assertIn("cannot return result 'out'", error['msgs'][0])
                pos = error['pos']
                self.assertIn(data[pos['offset']:pos['end_offset']],
                              (b'gate(flag) or_return', b'(gate(flag)) or_return', b'status(flag) or_return'))

    def test_parenthesized_fstring_call_keeps_arity_and_temporary_cleanup(self):
        for wrap in range(3):
            operand = '(' * wrap + 'read(f"{n}",pass)' + ')' * wrap
            source = ('package main\nread::proc(s:string,pass:bool)->(int,bool){return len(s),pass}\n'
                      'size::fn(n:int,pass:bool)->(v:int,ok:bool){'
                      f'value:={operand} or_return;return value,true}}\n'
                      'main::proc(){a,ok:=size(123,true);b,no:=size(123,false);'
                      'if a!=3 || !ok || b!=0 || no {panic("optional result")}}')
            self.source.write_text(source)
            for flags in ([], ['-disable-assert'], native.UNCHECKED):
                result = self.invoke('rust', flags=['--comptime=required', *flags])
                self.assertEqual(result.returncode, 0, result.stderr)
            stale = source.replace('(int,bool){return len(s),pass}', '(string,bool){return s,pass}')
            self.source.write_text(stale.replace('return value,true', 'return int(value[0]),true'))
            result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
            self.assertEqual(result.returncode, 1)
            error, = json.loads(result.stderr)['errors']
            self.assertEqual(error['code'], 'thor/fn-safety', error)
            pos = error['pos']
            self.assertEqual(self.source.read_bytes()[pos['offset']:pos['end_offset']], b'value[0]')

    def test_compile_time_branch_defers_use_the_enclosing_scope(self):
        for selected in ['when true {BODY}', 'when false {} else {BODY}',
                         '#switch 2 {case 1: case 2: BODY}']:
            for safe in (True, False):
                # A value remains readable up to the end of the enclosing
                # block. A defer that reads out must see the later rebind to b.
                action = 'defer delete(a)' if safe else 'defer delete(out)'
                self.source.write_text('package main\nf::fn()->(out:[]int){\n'
                    'a:=make([]int,2); b:=make([]int,3); out=a\n'
                    + selected.replace('BODY', action) +
                    '\nout=b;out[0]=a[0]\nreturn\n}\nmain::proc(){}\n')
                result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
                self.assertEqual(result.returncode, int(not safe), (selected, result.stderr))
                if not safe:
                    errors = json.loads(result.stderr)['errors']
                    self.assertEqual([(e['code'], e['pos']['line']) for e in errors],
                                     [('thor/fn-owner-cleanup', 3), ('thor/fn-safety', 6)], errors)
                    self.assertIn("cannot return result 'out'", errors[1]['msgs'][0])

    def test_results_are_checked_after_defers_and_expression_reads_before_them(self):
        for tail in ('return', 'return out'):
            for action in ('defer out=b', 'defer {out=b}', 'slot:=&out; defer slot^=b'):
                text = ('package main\nf::fn()->(out:[]int){a:=make([]int,2); '
                        'b:=make([]int,3);out=a;'+action+';delete(a);'+tail+'}\n'
                        'main::proc(){v:=f();if len(v)!=3{panic("owner")};delete(v)}')
                self.source.write_text(text)
                result = self.invoke('rust', flags=['--comptime=required'])
                self.assertEqual(result.returncode, 0, result.stderr)
        # A by-value scalar read happens while evaluating the return expression.
        # A deferred repair of its sibling result cannot make that read valid.
        self.source.write_text('package main\nf::fn()->(out:[]int,tag:int){a:=make([]int,2);'
            'b:=make([]int,3);out=a;defer out=b;delete(a);return out,a[0]}\nmain::proc(){}')
        result = self.invoke('rust', 'check', flags=['-json-errors'])
        self.assertEqual(result.returncode, 1)
        finding, = json.loads(result.stderr)['errors']
        pos = finding['pos']
        self.assertEqual(self.source.read_bytes()[pos['offset']:pos['end_offset']], b'a[0]')
        self.assertIn('before this use', finding['msgs'][0])

    def test_deferred_parallel_slot_write_in_a_generic_fn(self):
        source = """package main
swap::fn(n:$T)->(left:[]T,right:[]T){
    a:=make([]T,1);b:=make([]T,2)
    a[0]=n;b[1]=n
    defer left,right=right,left
    // Neither this shadow nor the nested procedure's result is an outer slot.
    {left:=0;defer left=1}
    leaf::proc()->(left:int){return 3}
    _=leaf()
    return a,b
}
result::fn(n:int)->int{
    left,right:=swap(n)
    defer delete(left);defer delete(right)
    if len(left)!=2 || len(right)!=1{return -1}
    return left[1]+right[0]
}
FOLDED::#run result(9)
main::proc(){n:=7;if result(n)!=14 || FOLDED!=18 {panic("parallel slot assignment")}}
"""
        self.source.write_text(source)
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            result = self.invoke('rust', flags=['--comptime=required', *flags])
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_scoped_and_explicit_defers_see_the_expected_live_owners(self):
        source = """package main
import "core:fmt"
import "core:mem"
// Tag each distinguishable allocation by its byte size. Inspection only
// queries the allocator metadata, including after an owner has been released.
watch::proc(t:^mem.Tracking_Allocator, trace:^[dynamic]int){
    mask:=0;for _,entry in t.allocation_map {mask+=entry.size}
    append(trace,mask)
}
pick::proc(t:^mem.Tracking_Allocator, trace:^[dynamic]int, route:int)->(out:[]u8){
    out=make([]u8,1)
    defer watch(t,trace)
    outer ~:= make([]u8,2)
    defer watch(t,trace)
    for _ in 0..<2 {
        defer watch(t,trace)
        inner ~:> make([]u8,4)
        defer watch(t,trace)
        if route==0 {return}
        if route==1 {break}
        if route==2 {continue}
        defer watch(t,trace)
    }
    return
}
main::proc(){
    for route in 0..<4 {
        t:mem.Tracking_Allocator
        mem.tracking_allocator_init(&t,context.allocator)
        defer mem.tracking_allocator_destroy(&t)
        trace:=make([dynamic]int,0,16);defer delete(trace)
        {
            context.allocator=mem.tracking_allocator(&t)
            out:=pick(&t,&trace,route)
            if len(t.allocation_map)!=1 || raw_data(out) not_in t.allocation_map {panic("result owner")}
            delete(out)
            if len(t.allocation_map)!=0 || len(t.bad_free_array)!=0 {panic("unbalanced cleanup")}
        }
        fmt.println(trace[:])
    }
}
"""
        self.source.write_text(source)
        expected = []
        for route in ('return', 'break', 'continue', 'normal'):
            trace = []
            for _ in range(2):
                if route == 'normal':
                    trace.append(7)
                trace.extend((7, 3))
                if route in ('return', 'break'):
                    break
            expected.append(str([*trace, 3, 1]))
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            result = self.invoke('rust', flags=['--comptime=required', *flags])
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.splitlines(), expected)

    def test_runtime_and_run_match_cleanup_trace_and_returned_allocation(self):
        source, expected = execution_program()
        self.source.write_text(source)
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=['--comptime=required', *flags])
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), expected)


# All choices for the inner and outer deferred result replacement. The
# intermediate marker digits make skipped, repeated and reordered cleanups
# distinguishable even when they happen to select the same final owner.
CHOICES = ('keep', 'a', 'b')
ROUTES = ('bare', 'explicit', 'break', 'continue', 'or_failure', 'normal', 'fallthrough')


def execution_oracle(inner, outer, route):
    owner, trace, ok = 'a', [], True

    def leave(registrations):
        nonlocal owner
        for marker, replacement in reversed(registrations):
            trace.append(str(marker))
            if replacement != 'keep':
                owner = replacement

    function = [(1, outer), (2, 'keep')]
    for _ in range(2):
        loop = [(3, 'keep')]
        nested = [(4, inner)]
        if route in ('bare', 'explicit', 'or_failure'):
            if route == 'explicit':
                owner = 'b'
            if route == 'or_failure':
                ok = False
            leave(nested)
            leave(loop)
            break
        if route in ('break', 'continue'):
            leave(nested)
            leave(loop)
            if route == 'break':
                break
            continue
        if route == 'fallthrough':
            leave([(8, 'keep')])  # leave the first case before entering the next
        nested.append((5, 'keep'))
        leave(nested)
        loop.append((6, 'keep'))
        leave(loop)
    if route in ('break', 'continue', 'normal', 'fallthrough'):
        function.append((7, 'keep'))
    leave(function)
    return 23 if owner == 'b' else 17, ''.join(trace), str(ok).lower()


def execution_program():
    def action(marker, replacement='keep'):
        write = '' if replacement == 'keep' else '; out=' + replacement
        return f'defer {{trace=trace*10+{marker}{write}}}'

    source = ['''package main
import "core:fmt"
import "core:mem"
import "core:slice"
gate::fn(ok:bool)->(int,bool){return 1,ok}
Sample::struct{tag:int, trace:i64, ok:bool}
''']
    folded = []
    live = []
    expected = []
    for index, (inner, outer) in enumerate(itertools.product(CHOICES, repeat=2)):
        source.append(f'''pick_{index}::fn(route:int)->(out:[]int, trace:i64, ok:bool) {{
    a:=make([]int,2); b:=make([]int,3); a[0]=17; b[0]=23; out=a; ok=true
    defer delete(a); defer delete(b); defer out=slice.clone(out)
    {action(1, outer)}
    when true {{ {action(2)} }}
    outer_loop: for _ in 0..<2 {{
        {action(3)}
        for _ in 0..<1 {{
            {action(4, inner)}
            switch route {{
            case 0: return
            case 1: return b,trace,true
            case 2: break outer_loop
            case 3: continue outer_loop
            case 6: {action(8)}; fallthrough
            case: value:=gate(route!=4) or_return; _=value
            }}
            {action(5)}
        }}
        {action(6)}
    }}
    {action(7)}
    return
}}
sample_{index}::fn(route:int)->Sample {{
    out,trace,ok:=pick_{index}(route); tag:=out[0]; delete(out)
    return Sample{{tag,trace,ok}}
}}''')
        folded.append(f'for r in 0..<{len(ROUTES)} {{ samples[{index * len(ROUTES)}+r]=sample_{index}(r) }}')
        live.append(f'for r in 0..<{len(ROUTES)} {{ check(pick_{index},r,FOLDED[{index * len(ROUTES)}+r]) }}')
        for route in ROUTES:
            tag, trace, ok = execution_oracle(inner, outer, route)
            expected.append(f'{tag} {trace} {ok}')
    count = len(expected)
    source.extend([f'fold::fn()->[{count}]Sample {{ samples:[{count}]Sample', *folded,
                   'return samples }', 'FOLDED :: #run fold()', '''
check::proc(pick:proc(int)->([]int,i64,bool), route:int, folded:Sample){
    tracker:mem.Tracking_Allocator
    mem.tracking_allocator_init(&tracker,context.allocator)
    defer mem.tracking_allocator_destroy(&tracker)
    observed:Sample
    {
        context.allocator=mem.tracking_allocator(&tracker)
        out,trace,ok:=pick(route)
        // Inspect ownership before reading. Exactly one whole payload survives.
        entry,live:=tracker.allocation_map[raw_data(out)]
        if !live || len(tracker.allocation_map)!=1 || entry.size!=len(out)*size_of(int){
            panic("returned owner is absent, partial or accompanied by a leak")
        }
        observed={out[0],trace,ok}
        delete(out)
        if len(tracker.allocation_map)!=0 || len(tracker.bad_free_array)!=0 {panic("cleanup imbalance")}
    }
    if observed!=folded {panic("runtime and #run disagree")}
    fmt.println(observed.tag, observed.trace, observed.ok)
}
main::proc(){''', *live, '}'])
    return '\n'.join(source) + '\n', expected
