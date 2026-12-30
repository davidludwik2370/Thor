"""Closed-executable vet decisions. All unsafe fixtures are only checked."""
import hashlib
import json
import os
import unittest
import platform
from pathlib import Path
import subprocess
from tests import test_rust_compiler as base


def ends_at(event, name):
    return bool(event['pos']) and event['pos']['file'].endswith(name)


def directory_matches(directory, digest):
    h = hashlib.sha256()
    for p in sorted(directory.iterdir()):
        if p.is_file() and p.suffix.lower() in ('.odin', '.thor', '.s', '.asm'):
            h.update(p.name.encode() + bytes([0]) + hashlib.sha256(p.read_bytes().replace(b'\r\n', b'\n')).digest())
    return h.hexdigest() == digest


class ProjectMemoryVerdictTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def check(self, body, verdict, *, declarations='', flags=(), files=None):
        self.source.write_text(f'package main\n{declarations}\nmain :: proc() {{\n{body}\n}}\n')
        for name, contents in (files or {}).items():
            path = self.app / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(contents)
        run = self.invoke('rust', 'vet', ['--vet=lifetime,leak', '--unverified', '-json-errors', *flags], directory=bool(files))
        self.assertEqual(run.returncode, {'safe': 0, 'undetermined': 0, 'unsafe': 3}[verdict], run.stderr)
        packet = json.loads(run.stderr)
        self.assertEqual(packet['memory_safety']['verdict'], verdict, packet['memory_safety'])
        return packet['memory_safety']

    def test_returned_static_slice_storage(self):
        declarations = """view :: proc() -> []int {
    data :> []int{11, 22, 33}
    return data[1:]
}
table :: proc() -> []int {
    data: []int > {6, 7}
    return data
}
"""
        for flags in [(), ('-disable-assert',)]:
            with self.subTest(flags=flags):
                self.check(
                    'first :> view()\nsecond :> view()\nother :> table()\n'
                    '_ = first[0]\n_ = second[1]\n_ = other[0]',
                    'safe', declarations=declarations, flags=flags)

    def test_returned_local_slice_storage(self):
        # Use only vet for stale inputs. Constant elements cannot promote
        # a mutable binding or extend the lifetime of an ordinary alias.
        for decl, result in [
                ('data := []int{11, 22}', 'data'),
                ('data: []int = {11, 22}', 'data[1:]'),
                ('data := []int{11, 22}; alias :> data', 'alias'),
                ('data :> []int{n, 22}', 'data'),
        ]:
            with self.subTest(decl=decl):
                declarations = ('import "core:fmt"\n'
                                'view :: proc(n: int) -> []int { ' + decl +
                                '; return ' + result + ' }')
                report = self.check('xs :> view(11)\nfmt.println(xs[0])', 'unsafe',
                                    declarations=declarations)
                self.assertIn('left scope', report['trace'][-1]['message'])

    def test_static_slice_does_not_confer_ownership(self):
        report = self.check('data :> []int{11, 22}\ndelete(data)', 'unsafe')
        self.assertIn('static slice data', report['trace'][-1]['message'])
        report = self.check('data := []int{11, 22}\nother := data\ndefer delete(other)', 'unsafe')
        self.assertIn('local array', report['trace'][-1]['message'])

    def test_empty_checked_and_unchecked_release_policy(self):
        for flags in [(), ('-disable-assert',)]:
            with self.subTest(flags=flags):
                self.check('', 'safe', flags=flags)
        report = self.check('', 'undetermined', flags=[flag for flag in base.UNCHECKED if not flag.startswith('-o:')])
        self.assertTrue(any('-no-bounds-check' in item['message'] for item in report['undetermined']))

    def test_measurement_project_composes_proofs(self):
        self.reviewed_sdk()
        fixture = Path(__file__).parent / 'fixtures/project_memory_proofs/readings.thor'
        self.source.write_bytes(fixture.read_bytes())
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(json.loads(run.stderr)['memory_safety']['verdict'], 'safe')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                values = list(map(int, run.stdout.split()))
                self.assertEqual(values[:4], [9, 25, 11, 5])
                self.assertEqual(len(values), 6)
                # The SDK also permits a failed thread creation to return nil.
                self.assertIn(values[4], (1, 2))
                self.assertIn(values[5], (2, 3))

    def test_checked_fn_owner_boundary(self):
        # Different algorithm, input shape and allocation size from the primes program.
        fn = """collect :: fn(xs: []int) -> (out: [dynamic]int) {
            for x in xs { if x > 0 { append(&out, x*x) } }
            return
        }"""
        body = """samples: [4]int
        samples[0] = 3
        positive := collect(samples[0:2])
        defer delete(positive)
        for x in positive { _ = x+1 }"""
        self.check(body, 'safe', declarations=fn)
        self.check(body, 'undetermined', declarations=fn, flags=['-no-bounds-check'])
        self.check(body + '\ndelete(positive)', 'undetermined', declarations=fn)
        alloc = 'pixels :: fn(n: int) -> []int { return make([]int, n) }'
        clean = 'row := pixels(3); saved := row[:]; _ = saved[0]; delete(row)'
        self.check(clean, 'safe', declarations=alloc)
        self.check('row ~:= pixels(3); for x in row { _ = x }', 'safe', declarations=alloc)
        self.check('samples: [4]int; samples[0] = 2; a ~:= collect(samples[:]); '
                   'b ~:= collect(a[:]); _ = len(b)', 'safe', declarations=fn)
        bad = 'row := pixels(3); saved := row[:]; delete(row); _ = saved[0]'
        trace = self.check(bad, 'unsafe', declarations=alloc)['trace']
        self.assertIn('after its release', trace[-1]['message'])

    def test_reviewed_string_parts_and_parser(self):
        self.reviewed_sdk()
        imports = 'import "core:strings"\nimport "core:strconv"\nimport "core:fmt"'
        for splitter in ['fields("11 21")', 'split("11:21", ":")', 'split_n("11:21", ":", 2)',
                         'split_lines("11\\n21")']:
            with self.subTest(splitter=splitter):
                self.check(f'words := strings.{splitter}; defer delete(words); '
                           'n, ok := strconv.parse_int(words[0]); '
                           'fmt.assertf(ok, "invalid input %v", words[0]); if !ok { panic("invalid") }; _ = n',
                           'safe', declarations=imports)
        self.check('words := strings.fields("a b"); delete(words); _ = words[0]',
                   'undetermined', declarations=imports)

    def test_fixed_region_queues_preserve_element_lifetimes(self):
        self.reviewed_sdk()
        setup = ('board: [4]int; queue: [dynamic]^int; defer delete(queue); '
                 'append(&queue, &board[1]); first := queue[0]; '
                 'next: [dynamic]^int; defer delete(next); append(&next, first); ')
        self.check(setup + 'p := pop(&queue); clear(&next); _ = p^', 'safe')
        exchange = 'exchange :: proc(a, b: ^$T) { a^, b^ = b^, a^ }'
        self.check(setup + 'exchange(&queue, &next); resize(&queue, 0); for p in next { p^ += 1 }',
                   'safe', declarations=exchange)
        self.check(setup + 'for p in next { exchange(&queue, &next); _ = p^ }', 'undetermined', declarations=exchange)
        self.check(setup + 'resize(&next, 3); p := next[2]; _ = p^', 'undetermined')
        self.check('queue: [dynamic]^int; defer delete(queue); '
                   '{ board: [4]int; append(&queue, &board[1]) }; p := queue[0]; _ = p^', 'undetermined')
        self.check('board: [4]int; queue: [dynamic]^int; defer delete(queue); '
                   'append(&queue, nil); p := queue[0]; _ = p^', 'undetermined')
        self.check(setup + 'p := pop(&queue); _ = p^', 'undetermined', flags=['-disable-assert'])

    def test_explicit_arena_slices_and_teardown(self):
        self.reviewed_sdk()
        imp = 'import "core:mem/virtual"'
        init = 'a: virtual.Arena; virtual.arena_init_growing(&a) or_else panic("arena"); '
        alloc = 'v := make([]int, 3, virtual.arena_allocator(&a)); '
        self.check(init + 'defer virtual.arena_destroy(&a); ' + alloc + '_ = v[0]', 'safe', declarations=imp)
        self.check(init + 'defer virtual.arena_destroy(&a); ' + alloc + 'virtual.arena_destroy(&a); _ = v[0]',
                   'unsafe', declarations=imp)
        self.check('a: virtual.Arena; ' + alloc + '_ = v[0]', 'undetermined', declarations=imp)

    arena_import = 'import pool "core:mem/virtual"'
    @staticmethod
    def region(name):
        return (f'{name}: pool.Arena; pool.arena_init_growing(&{name}) or_else panic("arena"); '
                f'defer pool.arena_destroy(&{name}); context.allocator = pool.arena_allocator(&{name}); ')

    def test_ambient_arena_ownership_across_scopes_and_helpers(self):
        self.reviewed_sdk()
        decl = self.arena_import + '\nfactory :: proc() -> []int { return make([]int, 2) }'
        outer, inner = self.region('batch'), self.region('scratch')
        for body, verdict in [
            (outer+'first := factory(); { '+inner+'junk := factory(); _ = junk[0] }; _ = first[0]', 'safe'),
            (outer+'first := factory(); alias := first; pool.arena_free_all(&batch); _ = alias[0]', 'unsafe'),
            (outer+'first := factory(); { '+inner+'first = factory() }; _ = first[0]', 'unsafe'),
            (outer+'first := factory(); pool.arena_free_all(&batch); fresh := factory(); _ = fresh[0]', 'safe'),
            (outer+'first := factory(); pool.arena_free_all(&batch); fresh := factory(); _ = first[0]', 'unsafe'),
        ]:
            with self.subTest(body=body):
                report = self.check(body, verdict, declarations=decl)
                if verdict == 'unsafe':
                    self.assertTrue(any('arena' in e['message'] for e in report['trace']))
                    self.assertIn('after', report['trace'][-1]['message'])

    def test_nested_rows_and_outer_headers_have_independent_lifetimes(self):
        self.reviewed_sdk()
        decl = self.arena_import+'\nRows :: [][]int'
        heap = self.region('headers')+'rows := make(Rows, 1); '
        inner = self.region('data')+'row := make([]int, 1); rows[0] = row; '
        for body, verdict in [
            (heap+'{ '+inner+'_ = rows[0][0] }', 'safe'),
            (heap+'{ '+inner+' }; _ = rows[0][0]', 'unsafe'),
            (heap+'{ '+inner+'pool.arena_free_all(&headers); _ = row[0] }', 'safe'),
            (heap+'{ '+inner+'pool.arena_free_all(&headers); _ = rows[0] }', 'unsafe'),
            ('xs := make([]int,1); defer delete(xs); '+self.region('scratch')+'_ = xs[0]', 'safe'),
        ]:
            with self.subTest(body=body):
                self.check(body, verdict, declarations=decl)

    def test_independent_virtual_backing_survives_an_outer_reset(self):
        self.reviewed_sdk()
        for kind in ('growing', 'static'):
            with self.subTest(kind=kind):
                body = self.region('outer')+f"""
                inner: pool.Arena
                pool.arena_init_{kind}(&inner) or_else panic("reserve")
                defer pool.arena_destroy(&inner)
                pool.arena_free_all(&outer)
                """
                self.source.write_text('package main\n'+self.arena_import+'\nmain :: proc(){'+body+'}')
                run = self.invoke('rust', 'vet', ['--vet=lifetime,leak','--unverified','-json-errors'])
                self.assertEqual(run.returncode,0,run.stderr)
                findings=json.loads(run.stderr)['errors']
                self.assertFalse(any('double free' in str(f) for f in findings),findings)

    def arena_leak_packet(self, declarations, body, checks='lifetime,leak', flags=(), rc=0):
        self.source.write_text(f'package main\n{self.arena_import}\n{declarations}\nmain :: proc(){{\n{body}\n}}\n')
        run = self.invoke('rust', 'vet', ['--vet='+checks,'--unverified','-json-errors',*flags])
        self.assertEqual(run.returncode, rc, run.stderr)
        packet = json.loads(run.stderr)
        self.assertNotIn('_proof_sites', run.stderr)
        notices = [f for f in packet['errors'] if f.get('code') == 'thor/leak-unknown']
        if 'memory_safety' in packet:
            self.assertEqual(packet['memory_safety']['leaks']['unverified'], len(notices))
            self.assertEqual(packet.get('unverified',{}).get('categories',{}).get('leak',0),len(notices))
        return packet, {f['pos']['offset'] for f in notices}

    def test_arena_leak_requires_the_allocating_instance_to_be_destroyed(self):
        self.reviewed_sdk()
        init = 'a: pool.Arena; pool.arena_init_growing(&a) or_panic; context.allocator = pool.arena_allocator(&a); '
        end = 'pool.arena_destroy(&a); '
        decl = """Node :: struct { n: int }
        choose :: proc(keep: bool) -> ^Node {
            item := new(Node) or_panic
            if keep { return item }
            return nil
        }
        """
        call = '_ = choose(false); '
        def check(body, present, *, extra='', verdict='safe', flags=()):
            packet, notices = self.arena_leak_packet(decl+extra, body, flags=flags, rc=3 if verdict=='unsafe' else 0)
            self.assertEqual(packet['memory_safety']['verdict'], verdict, packet)
            site = self.source.read_bytes().index(b'new(Node)')
            self.assertEqual(site in notices, present, packet)
            return packet
        # Correction runs still expose the local check before any entry
        # proof. Read-only leak lint can prove cleanup by the caller.
        _, raw = self.arena_leak_packet(decl, init+call+end, 'leak', flags=['--apply'])
        self.assertIn(self.source.read_bytes().index(b'new(Node)'), raw)
        for suffix in (end, '', 'pool.arena_free_all(&a)'):
            packet, notices = self.arena_leak_packet(decl, init+call+suffix, 'leak')
            self.assertNotIn('memory_safety', packet)
            self.assertEqual(self.source.read_bytes().index(b'new(Node)') in notices, suffix != end, packet)
        for body in (init+call+end, init+'defer '+end+call+'return',
                     '{'+init+call+end+'}; {'+init+call+end+'}'):
            with self.subTest(body=body): check(body,False)
        check(init+call+end,False,flags=['--no-cache','--unverified=error'])
        for body in (init+call, init+call+'pool.arena_free_all(&a)',init+call+'if true {return}; '+end,
                     init+call+'b: pool.Arena; pool.arena_init_growing(&b) or_panic; pool.arena_destroy(&b)',
                     call+'{'+init+call+end+'}', '{'+init+call+end+'}; '+call):
            with self.subTest(body=body): check(body,True)
        # Both branch orders matter. The summarized scalar return creates
        # two abstract paths, of which only one executes teardown.
        flag = 'guard :: fn(b: bool)->bool { b }\n'
        for condition in ('v','!v'):
            check('v := guard(false); '+init+call+'if '+condition+' {'+end+'}',True,extra=flag)
        check(init+call+end,True,extra='unvisited :: proc(){_ = choose(false)}\n')
        check(init+call+end,True,flags=['-no-bounds-check'],verdict='undetermined')
        unsafe = check(init+'p:=choose(true); '+end+'_ = p.n',True,verdict='unsafe')
        self.assertTrue(unsafe['memory_safety']['trace'])
        definite=check(init+call,True)
        self.assertGreater(definite['memory_safety']['leaks']['definite'],0)

    def test_arena_leak_recursive_row_growth_uses_inner_arena(self):
        self.reviewed_sdk()
        decl = """Tile :: struct { value: int }
        Rows :: [][dynamic]int
        populate :: proc(rows: ^Rows, tile: ^Tile, depth: int) {
            if depth == len(rows^) do return
            value := tile.value
            append(&rows[depth], value)
            populate(rows, tile, depth+1)
        }"""
        outer = self.region('headers')+'tile := Tile{value=1}; rows := make(Rows,2); '
        inner = self.region('data')
        fill = 'populate(&rows,&tile,0); '
        for name, body, checks, expected in [
                ('focused',outer+'{'+inner+fill+'}','leak',False),
                ('focused missing destroy',outer+'{'+inner.replace('defer pool.arena_destroy(&data); ','')+fill+'}','leak',True),
                ('nested',outer+'{'+inner+fill+fill+'}','lifetime,leak',False),
                ('missing inner destroy',outer+'{'+inner.replace('defer pool.arena_destroy(&data); ','')+fill+'}','lifetime,leak',True)]:
            with self.subTest(name=name):
                packet, notices = self.arena_leak_packet(decl,body,checks)
                if checks != 'leak': self.assertEqual(packet['memory_safety']['verdict'],'safe',packet)
                self.assertEqual(self.source.read_bytes().index(b'append(') in notices,expected,packet)

    def test_arena_leak_slice_allocation_and_partial_proof(self):
        self.reviewed_sdk()
        decl='pick :: proc(keep:bool)->[]int { v:=make([]int,3); if keep {return v}; return nil }'
        body=self.region('samples')+'_ = pick(false); '
        for checks, suffix, verdict, expected in [
            ('leak','','',False), ('lifetime,leak','','safe',False),
            ('leak','callback: proc(); callback()','',True),
            ('leak','callback: proc(); _ = transmute(uintptr)callback','',True),
            # A zero-initialized procedure variable is provably nil. Its call
            # is unsafe; converting an opaque address still stops the proof.
            ('lifetime,leak','callback: proc(); callback()','unsafe',True),
            ('lifetime,leak','callback: proc(); _ = transmute(uintptr)callback','undetermined',True)]:
            with self.subTest(checks=checks,suffix=suffix):
                packet, notices = self.arena_leak_packet(decl, body+suffix, checks, rc=3 if verdict=='unsafe' else 0)
                if verdict: self.assertEqual(packet['memory_safety']['verdict'],verdict,packet)
                self.assertEqual(self.source.read_bytes().index(b'make([]int,3)') in notices,expected,packet)

    def test_recursive_record_borrows_use_the_allocating_arena(self):
        self.reviewed_sdk()
        decl = self.arena_import + """
        Entry :: struct { score: int, next: ^Entry }
        entry :: proc() -> ^Entry { return new(Entry) or_else panic("allocation failed") }
        score :: proc(p: ^Entry) -> int {
            if p == nil { return 0 }
            own := p.score
            return own + score(p.next)
        }
        """
        setup = self.region('table')+'head := entry(); tail := entry(); tail.score = 3; head.next = tail; '
        for body, verdict in [
            (setup+'_ = score(head)', 'safe'),
            (setup+'pool.arena_free_all(&table); _ = score(head)', 'unsafe'),
            (setup+'{ '+self.region('scratch')+'tmp := entry(); head.next = tmp }; _ = score(head)', 'unsafe'),
            (setup+'{ '+self.region('scratch')+'tmp := entry(); tmp.next = head }; _ = score(head)', 'safe'),
            (setup+'head.next = head; _ = score(head)', 'undetermined'),
        ]:
            with self.subTest(body=body):
                result = self.check(body, verdict, declarations=decl)
                if verdict == 'unsafe':
                    self.assertIn('record', result['trace'][-1]['message'])

    def test_row_growth_preserves_current_headers_and_questions_retained_views(self):
        self.reviewed_sdk()
        decl = self.arena_import+'\nRows :: [][dynamic]int'
        setup = self.region('pages')+"""
            rows := make(Rows, 2)
            write :: proc(dst:^Rows, i, n: int) { append(&dst[i], n) }
            write(&rows, 0, 4)
            view := rows[0][:]
        """
        for tail, verdict in [
                ('write(&rows, 1, 8); _ = view[0]', 'safe'),
                ('write(&rows, 0, 8); _ = rows[0][0]', 'safe'),
                ('write(&rows, 0, 8); _ = view[0]', 'undetermined'),
                ('pool.arena_free_all(&pages); _ = rows[0]', 'unsafe'),
                ('pool.arena_free_all(&pages); _ = view[0]', 'undetermined')]:
            with self.subTest(tail=tail):
                report=self.check(setup+tail,verdict,declarations=decl)
                if 'write(&rows, 0, 8); _ = view' in tail:
                    self.assertTrue(any('relocated' in e['message'] for e in report['undetermined']))

    def test_arena_matrix_loops_preserve_only_live_rows_and_exclusive_worklists(self):
        self.reviewed_sdk()
        prefix = self.region('scratch') + 'bands := make([][]int, 4); '
        # Unequal row lengths, a potentially empty allocation, reverse views,
        # and a worklist whose backing gets replaced on one branch.
        loops = """
            for &band, i in bands {
                band = make([]int, i+2)
                for &v in band { v = 7 }
            }
            pending: [dynamic]int
            for v in bands[-1] { append(&pending, v) }
            #reverse for band in bands[:] {
                for &pos in pending { pos += 1 }
                if len(band) > 1 {
                    next: [dynamic]int
                    for pos in pending { append(&next, pos) }
                    delete(pending)
                    pending = next
                }
            }
            """
        self.check(prefix+loops, 'safe', declarations=self.arena_import)
        unchecked_sdk = self.check(prefix+loops,'undetermined',declarations=self.arena_import,flags=['-disable-assert'])
        self.assertTrue(any('initialization has no reviewed profile' in e['message'] for e in unchecked_sdk['undetermined']))
        for tail in (
                'for &p in pending { append(&pending, p) }',
                'many: [dynamic]int; for row in bands { for x in row { append(&many, x) } }',
                'for p in pending { delete(pending); _ = p }',
                'delete(pending); _ = pending[0]',
                'alias := pending; delete(pending); _ = alias[0]',
                'for p in pending { if p > 0 { delete(pending); continue } }',
                'pool.arena_free_all(&scratch); _ = bands[0]',
                'inspect(bands)',
                'delete(bands); _ = bands[0]',
                'for &band in bands { band = make([]int, 2000000) }'):
            with self.subTest(tail=tail):
                self.check(prefix+loops+tail, 'undetermined',
                           declarations=self.arena_import+'\ninspect :: proc(rows: [][]int) { _ = rows }')

    def test_only_completed_entry_proof_discharges_lifetime_findings(self):
        self.reviewed_sdk()
        fixture = Path(__file__).parent/'fixtures/project_memory_proofs/covered_lifetimes.thor'
        source = fixture.read_text()
        def report(text, *flags, status=0):
            self.source.write_text(text)
            run = self.invoke('rust','vet',['--vet=lifetime,leak','--unverified','-json-errors',*flags])
            self.assertEqual(run.returncode,status,run.stderr)
            packet = json.loads(run.stderr)
            self.assertNotIn('_proof_sites',run.stderr)
            return packet
        def lifetimes(packet):
            return {e['pos']['offset'] for e in packet['errors'] if e.get('code')=='thor/lifetime-unknown'}

        raw = lifetimes(report(source,'--vet=lifetime'))
        self.assertGreaterEqual(len(raw),3)
        for flags in ([], ['--unverified=error'], ['--no-cache']):
            packet = report(source,*flags)
            self.assertEqual(packet['memory_safety']['verdict'],'safe')
            self.assertFalse(lifetimes(packet))
        for text in (source.replace('main :: proc() { inspect() }','main :: proc() { if false { inspect() } }'),
                     source+'never_called :: proc() { inspect() }\n'):
            packet = report(text)
            self.assertEqual(packet['memory_safety']['verdict'],'safe')
            self.assertEqual(lifetimes(packet),raw)
        packet = report(source,'-no-bounds-check')
        self.assertEqual(packet['memory_safety']['verdict'],'undetermined')
        self.assertEqual(lifetimes(packet),raw)
        # A proof that stops after reaching the matching sites cannot discharge them.
        partial=report(source.replace('{ inspect() }','{ inspect(); callback:proc(); callback() }'))
        self.assertEqual(partial['memory_safety']['verdict'],'undetermined')
        self.assertEqual(lifetimes(partial),raw)
        unsafe=report(source.replace('{ inspect() }','{ v := make([]int,1); delete(v); _ = v[0] }'),status=3)
        self.assertEqual(unsafe['memory_safety']['verdict'],'unsafe')
        self.assertTrue(unsafe['memory_safety']['trace'])
        self.assertEqual(lifetimes(unsafe),raw)
        self.assertIn('thor/lifetime',{e.get('code') for e in unsafe['errors']})

    def test_entry_proof_distinguishes_matching_spans_in_other_files(self):
        self.reviewed_sdk()
        fixture = Path(__file__).parent/'fixtures/project_memory_proofs/covered_lifetimes.thor'
        source = fixture.read_text()
        self.source.write_text(source)
        other = self.app/'other.thor'
        other.write_text(source.split('main :: proc()')[0].replace('inspect ::','collect ::'))
        flags = ['--vet=lifetime,leak','--unverified','-json-errors']
        run = self.invoke('rust','vet',flags,directory=True)
        self.assertEqual(run.returncode,0,run.stderr)
        packet = json.loads(run.stderr)
        self.assertEqual(packet['memory_safety']['verdict'],'safe')
        files = [e['pos']['file'] for e in packet['errors'] if e.get('code')=='thor/lifetime-unknown']
        self.assertGreaterEqual(len(files),3)
        self.assertEqual(set(files),{str(other)})

    def test_entry_proof_retains_attribute_initializer_and_arena_generation_checks(self):
        self.reviewed_sdk()
        init = 'pool.arena_init_growing(&arena) or_panic; '
        setup = 'arena: pool.Arena; '+init+'defer pool.arena_destroy(&arena); '
        owner = 'bytes := make([]int,1,pool.arena_allocator(&arena)); '
        self.check(setup+owner+'@(unused) first := bytes[0]', 'safe', declarations=self.arena_import)
        report = self.check(setup+owner+'pool.arena_free_all(&arena); @(unused) first := bytes[0]',
                            'unsafe',declarations=self.arena_import)
        self.assertIn('release',report['trace'][-1]['message'])
        self.check(setup+init,'undetermined',declarations=self.arena_import)

    def test_completed_entry_proof_keeps_unrelated_notices_and_leaks(self):
        self.reviewed_sdk()
        fixture = Path(__file__).parent/'fixtures/project_memory_proofs/covered_lifetimes.thor'
        self.source.write_text(fixture.read_text()+'''take :: proc(b:bool)->^int {p:=new(int); if b {return p}; return nil}
unknown :: proc(cb:proc(xs:[]int)){v~:=make([]int,2);cb(v)}
''')
        flags=['--vet=lifetime,leak']
        for mode, status in [('summary',0),('show',0),('error',1)]:
            run=self.invoke('rust','vet',[*flags,'--unverified='+mode,'-json-errors'])
            self.assertEqual(run.returncode,status,run.stderr)
            p=json.loads(run.stderr)
            self.assertEqual(p['memory_safety']['verdict'],'safe')
            self.assertEqual(p['memory_safety']['leaks'],{'definite':0,'unverified':1})
            self.assertEqual(p['unverified']['categories'],{'lifetime':1,'leak':1})
            self.assertEqual(p['unverified']['count'],2)
            locations={e['code']:e['pos']['offset'] for e in p['errors']}
            self.assertEqual(locations['thor/lifetime-unknown'],self.source.read_bytes().index(b'cb(v)'))
        text=self.invoke('rust','vet',flags)
        self.assertEqual(text.returncode,0,text.stderr)
        self.assertIn('Unverified analysis: 1 finding at 1 source location.',text.stderr)
        self.assertIn('Possible leaks: 1 finding at 1 source location.',text.stderr)
        self.assertEqual(text.stderr.count('Show details'),1)

    def test_arena_matrix_loops_require_a_closed_scope_and_valid_input_rows(self):
        self.reviewed_sdk()
        render = 'for row in rows { for val in row { _ = val } }'
        alloc = 'rows := make([][]int,1); '
        # The outer header survives, but the inner buffer does not.
        self.check(self.region('outer')+alloc+'{ '+self.region('inner')+
                   'r := make([]int,1); rows[0] = r }; '+render,
                   'undetermined', declarations=self.arena_import)
        # A by-reference pass over a caller-owned header cannot assert that
        # the caller receives valid rows after this arena is destroyed.
        decl=(self.arena_import+'\nrender :: proc(rows: [][]int) {'+self.region('scratch')+
              'for &row in rows { row = make([]int,1) } }')
        self.check(alloc+'render(rows); _ = rows[0][0]', 'undetermined', declarations=decl)
        self.check(self.region('scratch')+alloc+render, 'undetermined',
                   flags=['-no-bounds-check'],declarations=self.arena_import)

    def test_recursive_graph_and_private_matrix_compose_across_calls(self):
        self.reviewed_sdk()
        graph = self.arena_import + """
        Reading :: struct { next: ^Reading, value: int }
        length :: proc(r: ^Reading) -> int {
            if r == nil do return 0
            return 1 + length(r.next)
        }
        render :: proc(r: ^Reading) {""" + self.region('work') + """
            n := length(r)
            rows := make([][]int, n)
            for &row, i in rows { row=make([]int,i+1); for &val in row { val=2 } }
            #reverse for row in rows { for val in row { _=val } }
        }
        """
        setup = self.region('records') + """
            head := Reading{}
            item := new(Reading) or_else panic("reading")
            head.next = item
        """
        self.check(setup+'render(&head); render(item)', 'safe', declarations=graph)
        self.check(setup+'pool.arena_free_all(&records); _=head.next.value; render(&head)',
                   'unsafe', declarations=graph)
        report=self.check(setup+'render(&head); pool.arena_free_all(&records); _=item.value',
                          'undetermined', declarations=graph)
        self.assertTrue(any('Reaching later operations' in e['message'] for e in report['undetermined']))

    def test_arena_matrix_rune_conversion_runs_in_all_configurations(self):
        self.reviewed_sdk()
        decl=self.arena_import+'\nimport "core:fmt"\nimport u "core:unicode/utf8"'
        app=self.region('local')+"""
            lines := make([][]rune, 2)
            for &line, i in lines {
                line = make([]rune, i+1)
                for &r in line { r = 'ñ' }
            }
            #reverse for line in lines {
                text, _ := u.runes_to_string(line)
                fmt.println(text)
            }
        """
        self.check(app, 'safe', declarations=decl)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            run=self.invoke('rust','run',flags)
            self.assertEqual(run.returncode,0,run.stderr)
            self.assertEqual(run.stdout.splitlines(),['ññ','ñ'])

    def test_checked_scalar_helper_under_an_arena(self):
        self.reviewed_sdk()
        decl=self.arena_import+"""
        width :: fn(n: int) -> int { w := 1; for _ in 1..<n { w=w*2+1 }; return w }
        """
        setup=self.region('scratch')+'data := make([]int,2); '
        self.check(setup+'if width(4)==15 { pool.arena_free_all(&scratch); _=data[0] }',
                   'unsafe', declarations=decl)
        self.check(setup+'if width(4)!=15 { pool.arena_free_all(&scratch); _=data[0] }',
                   'safe', declarations=decl)

    def test_tree_relinking_named_results_and_optional_status(self):
        self.reviewed_sdk()
        decl = self.arena_import + """
        Cell :: struct { left, right: ^Cell, count: int }
        add :: proc(host: ^Cell, side: enum {a, b} = .a) -> (leaf: ^Cell, ok: bool) #optional_ok {
            leaf = new(Cell) or_else panic("alloc")
            switch side {
            case .a: host.left = leaf
            case .b: host.right = leaf
            }
            ok = true
            return
        }
        height :: proc(p: ^Cell, n := 0) -> int {
            if p == nil do return n
            return max(height(p.left, n+1), height(p.right, n+1))
        }
        flip :: proc(p: ^Cell) {
            if p == nil do return
            p.left, p.right = p.right, p.left
            flip(p.left)
            flip(p.right)
        }
        """
        setup = self.region('heap')+'top := Cell{}; leaf := add(&top); _ = add(leaf,.b); '
        self.check(setup+'flip(&top); _ = height(&top)', 'safe', declarations=decl)
        self.source.write_text('package main\nimport "core:fmt"\n'+decl+'\nmain :: proc(){'+
                               setup+'fmt.println(height(&top)); flip(&top); fmt.println(height(&top))}')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run=self.invoke('rust','run',flags)
                self.assertEqual(run.returncode,0,run.stderr)
                self.assertEqual(run.stdout.split(),['3','3'])
        # The new right edge is the old left edge. A cleanup before the swap
        # must still be visible when the swapped link is actually followed.
        self.check(setup+'pool.arena_free_all(&heap); top.left, top.right = top.right, top.left; '
                   '_ = top.right.count', 'unsafe', declarations=decl)
        self.check(setup+'if height(&top) == 3 { pool.arena_free_all(&heap); _ = leaf.count }',
                   'unsafe', declarations=decl)

    def test_record_proof_requires_live_addresses_and_supported_effects(self):
        self.reviewed_sdk()
        decl = self.arena_import + """
        Item :: struct { n: int, next: ^Item }
        fresh :: proc() -> ^Item { return new(Item) or_else panic("oom") }
        change :: proc(p: ^Item) -> int { p.n = 2; return p.n }
        """
        body = self.region('pool_state')+'p := fresh(); '
        self.check(body+'{ local := Item{}; p.next = &local }; _ = p.next.n', 'unsafe', declarations=decl)
        self.check(body+'copy := p; pool.arena_destroy(&pool_state); _ = copy.n', 'unsafe', declarations=decl)
        self.check(body+'copy := p; copy = nil; _ = copy.n', 'unsafe', declarations=decl)
        self.check(body+'_ = max(change(p), change(p))', 'undetermined', declarations=decl)
        self.check(body+'raw := new(Item); _ = raw.n', 'undetermined', declarations=decl)
        self.check(body+'backing := pool_state; _ = backing', 'undetermined', declarations=decl)
        self.check(body+'free(p); _ = p.n', 'undetermined', declarations=decl)

    def test_zip_of_local_fixed_columns(self):
        self.check('a: [3]int; b: [3]int; z := soa_zip(x=a[:], y=b[:]); '
                   'for row in z { _ = row.x + row.y }', 'safe')
        self.check('a: [3]int; b := make([]int, 3); z := soa_zip(x=a[:], y=b); '
                   'delete(b); for row in z { _ = row.y }', 'undetermined')

    def test_zip_mixed_columns_and_scoped_format(self):
        self.reviewed_sdk()
        body = """names :> []string{"red","green"}
        ids :> []int{10,20,30}
        joined := soa_zip(name=names, id=ids)
        for row in joined {
            label ~:> f"{row.name}-{row.id}"
            fmt.println(label)
        }"""
        self.check(body, 'safe', declarations='import "core:fmt"')
        self.check('v := make([]int,2); alias := v[:]; delete(v); _ = alias[0]', 'unsafe')

    def test_later_directive_does_not_hide_earlier_violation(self):
        self.reviewed_sdk()
        late='\nunused :: #force_inline proc() {}'
        stale='row:=make([]int,4); view:=row[:]; delete(row); _=view[0]'
        report=self.check(stale+late, 'unsafe')
        self.assertIn('after its release', report['trace'][-1]['message'])
        # A return can prevent the access. A triggered bounds trap also stops execution.
        for stop in ('if len(row)==4 {return}', '_=row[99]'):
            with self.subTest(stop=stop):
                self.source.write_text('package main\nmain :: proc() {row:=make([]int,4); '+
                                       stop+'; delete(row); _=row[0]'+late+'\n}')
                run=self.invoke('rust','vet',['--unverified','-json-errors'])
                self.assertEqual(run.returncode,0,run.stderr)
                self.assertIn(json.loads(run.stderr)['memory_safety']['verdict'],('safe','undetermined'))

    def test_checked_callback_and_static_result(self):
        decl = """apply :: fn(n:int, f:fn(x:int)->int)->int { f(n) }
        counter :: proc()->^int { @static n := 1; n += 1; return &n }"""
        self.check('square :> fn(x:int)->int{x*x}; _ = apply(3,square) + counter()^',
                   'safe', declarations=decl)
        self.check('_ = apply(3,fn(x:int)->int{x+1})', 'safe', declarations=decl)

    def test_builder_result_and_omitted_named_default(self):
        self.reviewed_sdk()
        decl = """import "core:fmt"
        import "core:strings"
        label :: proc(#any_int n:int)->string {
            b: strings.Builder
            text := fmt.aprint(n)
            defer delete(text)
            for r in text { strings.write_rune(&b,r) }
            return strings.to_string(b)
        }
        output :: proc(a:int, spacer:=false, verbose:=false) {
            if verbose { s:=label(a); defer delete(s); fmt.println(s) }
        }"""
        self.check('output(42,verbose=true)', 'safe', declarations=decl)
        self.check('output(42,verbose=true)', 'undetermined',
                   declarations=decl.replace('return strings.to_string(b)',
                                             'strings.builder_destroy(&b); return strings.to_string(b)'))

    def test_graph_queue_requires_initialized_live_root(self):
        decl = """Cell :: struct {link:^Cell, value:int}
        Grid :: struct {cells:[3]Cell}
        visit :: proc(g:^Grid) {
            q := make([dynamic]^Cell,len=1,cap=3)
            defer delete(q)
            FILL
            for p in q { g.cells[1].link=p; p.value+=1 }
        }"""
        init = 'q[0]=&g.cells[0]'
        self.check('g:Grid; visit(&g)', 'safe', declarations=decl.replace('FILL', init))
        for fill in ('', 'if g.cells[0].value==2 { '+init+' }',
                     '{ local:Cell; q[0]=&local }'):
            with self.subTest(fill=fill):
                self.check('g:Grid; visit(&g)', 'undetermined', declarations=decl.replace('FILL',fill))

    def test_graph_link_guard_is_field_and_invocation_specific(self):
        decl = """Cell :: struct { left,right:^Cell, weight:int }
        Grid :: struct {cells:[3]Cell}
        read :: proc(using c:Cell)->int {return left.weight}
        walk :: proc(g:^Grid) {
            for item in g.cells {
                c := item
                GUARD
                _ = read(c)
            }
        }"""
        body='g:Grid; g.cells[2].left=&g.cells[0]; walk(&g)'
        self.check(body, 'safe', declarations=decl.replace('GUARD','if c.left==nil do continue'))
        for guard in ('', 'if c.right==nil do continue',
                      'if c.left==nil do continue; c.left=nil'):
            with self.subTest(guard=guard):
                self.check(body,'undetermined',declarations=decl.replace('GUARD',guard))

    def test_graph_summary_cannot_be_reused_for_an_unguarded_call(self):
        decl = """Cell :: struct {link:^Cell, n:int}
        read :: proc(c:Cell)->int {return c.link.n}
        visit :: proc(cells:^[2]Cell) {
            for item in cells^ {
                c:=item
                if c.link==nil do continue
                _ = read(c)
            }
        }"""
        self.check('a:[2]Cell; a[0].link=&a[1]; visit(&a); _=read(a[1])',
                   'undetermined',declarations=decl)

    def test_drawing_contracts_require_bounded_inputs(self):
        self.reviewed_sdk()
        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        imports = 'import rl "vendor:raylib"'
        body = """rl.InitWindow(160,120,"test")
        if !rl.IsWindowReady() {return}
        PAD :: "." * 3
        rl.SetWindowTitle(PAD + "test")
        size:=i32(14)
        if rl.IsKeyDown(.A) {size=18}
        rl.BeginDrawing()
        rl.DrawPoly({0,0},6,4,0,rl.RED)
        rl.DrawText("sample",1,1,size,rl.BLACK)
        rl.EndDrawing()
        rl.CloseWindow()"""
        self.check(body,verdict,declarations=imports)
        for bad in (body.replace('size=18','size=0'), body.replace('},6,','},0,'),
                    body.replace('rl.BeginDrawing()', 'rl.DrawPoly({0,0},6,4,0,rl.RED); rl.BeginDrawing()')):
            with self.subTest(bad=bad):
                self.check(bad,'undetermined',declarations=imports)

    def test_graph_and_builder_native_configurations(self):
        self.source.write_text("""package main
import "core:fmt"
import "core:strings"
Cell :: struct {link:^Cell, weight:int}
read :: proc(using c:Cell)->int {return link.weight}
word :: proc()->string {
    b: strings.Builder
    strings.write_rune(&b,'x')
    return strings.to_string(b)
}
main :: proc() {
    grid: [2]Cell
    grid[0].link=&grid[1]
    grid[1].weight=7
    word_copy:=word(); defer delete(word_copy)
    for c in grid {
        if c.link==nil do continue
        fmt.println(read(c), word_copy)
    }
}
""")
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run=self.invoke('rust','run',flags)
                self.assertEqual(run.returncode,0,run.stderr)
                self.assertEqual(run.stdout.strip(),'7 x')

    def test_pmap_joined_values_and_opaque_callback(self):
        self.reviewed_sdk()
        imp = 'import "thor:basic"'
        for kind in ['fn', 'proc']:
            with self.subTest(kind=kind):
                self.check('jobs: [4]int; vals := basic.pmap(jobs[:], square, workers=2); '
                           'defer delete(vals); for n in vals { _ = n*n }', 'safe',
                           declarations=imp + f'\nsquare :: {kind}(v: int) -> int {{ return v*v }}')
        self.check('jobs: [4]int; vals ~:> basic.pmap(jobs[:], square); _ = vals[0]', 'safe',
                   declarations=imp + '\nsquare :: fn(v: int) -> int { v*v }')
        bad = imp + '\ntotal: int\nsquare :: proc(v: int) -> int { total += v; return total }'
        self.check('jobs: [4]int; vals := basic.pmap(jobs[:], square); defer delete(vals)',
                   'undetermined', declarations=bad)

    def test_workers_require_disjoint_live_cells_and_join(self):
        self.reviewed_sdk()
        decl = 'import "core:thread"\ninc :: proc(p: ^int) { p^ += 1 }'
        launch = lambda h, i: f'{h} := thread.create_and_start_with_poly_data(&cells[{i}], inc)\n'
        close = lambda h: f'if {h} != nil {{ thread.join({h}); thread.destroy({h}) }}\n'
        first = 'cells: [2]int\n' + launch('a', 0)
        self.check(first + launch('b', 1) + close('b') + close('a') + '_ = cells[1]', 'safe', declarations=decl)
        self.check(first + launch('b', 0) + close('a') + close('b'), 'undetermined', declarations=decl)
        self.check('cells: [2]int\n' + launch('a', 1) + launch('b', -1) + close('a') + close('b'),
                   'undetermined', declarations=decl)
        self.check(first + '_ = cells[0]\n' + close('a'), 'undetermined', declarations=decl)
        self.check(first, 'undetermined', declarations=decl)
        self.check(first + close('a'), 'undetermined', declarations=
                   'import "core:thread"\ng: ^int\ninc :: proc(p: ^int) { g = p }')

    def test_checked_fn_accepts_live_view_and_explores_scalar_result(self):
        self.check('v ~:= make([]int, 3)\nv[0] = 2\nif first(v[:]) == 2 { _ = v[1] }',
                   'safe', declarations='first :: fn(xs: []int) -> int { xs[0] }')

    def test_definite_use_after_free_witness_follows_helper_and_alias(self):
        report = self.check('v := make([]int, 3)\nview := v[1:]\ndelete(v)\nconsume(view)',
                            'unsafe', declarations='consume :: proc(xs: []int) { _ = xs[0] }')
        trace = report['trace']
        messages = '\n'.join(item['message'] for item in trace)
        for word in ['Enter main', 'Allocate', "Bind 'view'", 'Release', "Call 'consume'", 'after its release']:
            self.assertIn(word, messages)
        self.assertEqual(trace[-1]['pos']['line'], 2)
        self.assertTrue(ends_at(trace[-1], 'main.thor'))

    def test_unreachable_helper_and_untaken_branch(self):
        bug = 'v := make([]int, 1); delete(v); _ = v[0]'
        for body in ['', 'if false { bad() }', 'if true { return }; bad()']:
            with self.subTest(body=body):
                self.check(body, 'safe', declarations=f'bad :: proc() {{ {bug} }}')
        self.check('if true { bad() }', 'unsafe', declarations=f'bad :: proc() {{ {bug} }}')

    def test_bounded_alias_branch_and_cleanup_matrix(self):
        # One real branch, two backing allocations. The independent oracle
        # compares the selected allocation with the one released on that path.
        for condition in (True, False):
            for left_arm in ('a', 'b'):
                for right_arm in ('a', 'b'):
                    for released in ('a', 'b'):
                        for release_first in (False, True):
                            with self.subTest(case=(condition, left_arm, right_arm, released, release_first)):
                                selected = left_arm if condition else right_arm
                                body = [
                                    'a := make([]int, 2)', 'b := make([]int, 2)',
                                    'view := a[:]',
                                    f'if {str(condition).lower()} {{ view = {left_arm}[:] }} else {{ view = {right_arm}[:] }}',
                                ]
                                read, cleanup = 'observe(view)', f'delete({released})'
                                body.extend((cleanup, read) if release_first else (read, cleanup))
                                self.check('\n'.join(body), 'unsafe' if release_first and selected == released else 'safe',
                                           declarations='observe :: proc(s: []int) { _ = s[0] }')

    def test_second_release_and_scoped_cleanup(self):
        for body in ['v := make([]int, 2); defer delete(v); delete(v)',
                     'v ~:= make([]int, 2); delete(v)',
                     'v := make([]int, 2); other := v; delete(v); delete(other)']:
            with self.subTest(body=body):
                trace = self.check(body, 'unsafe')['trace']
                self.assertIn('second time', trace[-1]['message'])

    def test_safe_defer_and_early_return(self):
        self.check('helper(true); helper(false)', 'safe', declarations=
                   'helper :: proc(b: bool) { v := make([]int, 1); defer delete(v); if b { return }; _ = v[0] }')

    def test_loop_and_cell_values(self):
        self.check('v ~:= make([]int, 2); for i in 0..<2 { v[i] = i }; if v[1] != 1 { delete(v) }', 'safe')

    def test_native_checked_trap_ends_path(self):
        self.check('v := make([]int, 2); _ = v[2]; delete(v); delete(v)', 'safe')

    def test_assert_elision_changes_reachability(self):
        body = 'v := make([]int, 2); assert(len(v) == 99); delete(v); delete(v)'
        self.check(body, 'safe')
        self.check(body, 'unsafe', flags=['-disable-assert'])

    def test_leak_findings_are_independent(self):
        report = self.check('v := make([]int, 2); _ = v', 'safe')
        self.assertEqual(report['leaks']['unverified'], 1)
        self.assertEqual(report['undetermined'], [])
        report = self.check('v := make([]int, 2, allocator=runtime.heap_allocator()); _ = v',
                            'undetermined', declarations='import "base:runtime"')
        self.assertEqual(report['leaks']['definite'], 1)

    def test_stale_input_to_checked_function_cannot_be_certified(self):
        body = 'v := make([]int, 2); delete(v); _ = first(v)'
        out = self.check(body, 'unsafe',
                         declarations='first :: fn(xs: []int) -> int { xs[0] }')
        self.assertEqual([(e['pos']['line'], e['pos']['column']) for e in out['trace'][-3:]],
                         [(4, 22), (2, 33), (4, 37)])
        out = self.check(body, 'undetermined',
                         declarations='first :: fn(xs: []int) -> int { len(xs) }')
        self.assertTrue(any('live input' in e['message'] for e in out['undetermined']))

    def test_unresolved_callback_includes_actual_location(self):
        self.check('cb := helper; cb()', 'safe', declarations='helper :: proc() {}')
        out = self.check('cb: proc() = hook; cb()', 'undetermined',
                         declarations='helper :: proc() {}\nhook: proc() = helper')
        self.assertTrue(any("'hook'" in e['message'] and e['pos']['line'] == 5
                            for e in out['undetermined']), out)

    def test_blocker_diagnostics_preserve_verdicts(self):
        foreign = ('foreign import native "system:c"\n'
                   'foreign native { inspect :: proc(p: ^int, n: int) --- }\n'
                   'view :: proc(xs: []int) { if len(xs) > 0 { inspect(&xs[0],len(xs)) } }')
        stale = 'read :: proc(xs: []int) { _ = xs[0] }'
        cases = [
            ('xs := make([]int, 2); view(xs); delete(xs)', foreign, (), 'undetermined'),
            ('xs := make([]int, 2); a := xs[:]; delete(xs); read(a)', stale, (), 'unsafe'),
            ('for i in 0..<9 { a := make([]int,1); delete(a) }', '', (), 'safe'),
            ('', '', ('-no-bounds-check',), 'undetermined'),
        ]
        for body, decl, flags, verdict in cases:
            with self.subTest(body=body):
                report = self.check(body, verdict, declarations=decl, flags=flags)
                self.assertEqual(bool(report['trace']), verdict == 'unsafe')

    def test_foreign_blocker_reports_active_call_chain_and_live_argument(self):
        library = ('package reader\nforeign import native "system:c"\n'
                   'foreign native { inspect :: proc(p: ^int, n: int) --- }\n'
                   'read :: proc(xs: []int) { if len(xs) > 0 { inspect(&xs[0],len(xs)) } }')
        source = 'xs := make([]int,2); done(); forward(xs); delete(xs)'
        decl = 'import "reader"\ndone :: proc() {}\nforward :: proc(a: []int) { reader.read(a) }'
        r = self.check(source, 'undetermined', declarations=decl, files={'reader/lib.thor': library})
        e = next(e for e in r['undetermined'] if "Foreign call 'inspect'" in e['message'])
        self.assertEqual(e['call_chain'], ['main', 'forward', 'read'])
        self.assertEqual(e['operation'], 'inspect(&xs[0],len(xs))')
        pos = e['pos']
        self.assertEqual(pos['line'], pos['end_line'])
        self.assertEqual(library.splitlines()[pos['line']-1][pos['column']-1:pos['end_column']-1], e['operation'])
        self.assertTrue(ends_at(e, 'lib.thor'))
        self.assertIn('live slice of 2', e['argument_state'])
        self.assertIn('retain', e['message'])
        for flags, show in (([], False), (['--unverified'], True)):
            run = self.invoke('rust', 'vet', flags, directory=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual('Call chain: main' in run.stderr, show)
            self.assertEqual(e['argument_state'] in run.stderr, show)

    def test_unknown_call_does_not_evaluate_sibling_arguments_for_diagnostics(self):
        decl = ('foreign import native "system:c"\n'
                'foreign native { inspect :: proc(p: ^int, n: int) --- }\n'
                'size :: proc(xs: []int) -> int { return len(xs) }')
        r = self.check('xs := make([]int,2); inspect(&xs[0],size(xs)); delete(xs)',
                       'undetermined', declarations=decl)
        e = next(e for e in r['undetermined'] if "Foreign call 'inspect'" in e['message'])
        self.assertNotIn('argument_state', e)

    def test_local_blocker_and_budget_locations(self):
        work = 'work :: proc() { p:=new(int) or_panic; defer free(p); for i in 0..<9 { xs:=make([]int,1); delete(xs) } }'
        self.check('work()', 'safe', declarations=work)
        r = self.check('work()', 'undetermined', declarations=work.replace('delete(xs)', 'delete(xs); _=len(xs)'))
        budget = next(e for e in r['undetermined'] if 'Branch budget' in e['message'])
        self.assertEqual(budget['operation'], 'make([]int,1)')
        self.assertEqual(budget['call_chain'], ['main', 'work'])

        body = 'view := make([]int,2); delete(view); check_view(view)'
        wrapper = '\ncheck_view :: proc(a: []int) { _ = first(a) }'
        r = self.check(body, 'unsafe',
                       declarations='first :: fn(xs: []int) -> int { xs[0] }' + wrapper)
        self.assertEqual([(e['pos']['line'], e['pos']['column']) for e in r['trace'][-4:]],
                         [(5, 24), (5, 38), (2, 33), (3, 36)])
        r = self.check(body, 'undetermined',
                       declarations='first :: fn(xs: []int) -> int { len(xs) }' + wrapper)
        stale = next(e for e in r['undetermined'] if 'live input' in e['message'])
        self.assertEqual(stale['operation'], 'a')
        self.assertEqual(stale['call_chain'], ['main', 'check_view'])

        r = self.check('for i in 0..<40 { _ = wrap(i) }', 'undetermined',
                       declarations='global: int\nwrap :: proc(x:int) -> int { return write(x) }\n'
                                    'write :: proc(x:int) -> int { global += x; return global }')
        dest = next(e for e in r['undetermined'] if 'destination' in e['message'])
        self.assertEqual(dest['call_chain'], ['main', 'wrap', 'write'])
        self.assertEqual(dest['operation'], 'global')

        r = self.check('', 'undetermined', flags=['-no-bounds-check'])
        config = next(e for e in r['undetermined'] if '-no-bounds-check' in e['message'])
        self.assertIsNone(config['pos'])
        self.assertNotIn('call_chain', config)

    def test_directive_points_to_actual_token(self):
        r = self.check('// #no_bounds_check in a comment\n_ = f"{1}"\n#no_bounds_check { _ = 7 }', 'undetermined')
        directive = next(e for e in r['undetermined'] if 'local unchecked directive' in e['message'])
        self.assertEqual(directive['operation'], '#no_bounds_check')
        self.assertEqual(directive['pos']['line'], 6)
        self.assertEqual(directive['call_chain'], [])

        r = self.check('// #no_bounds_check in a comment\n_ = f"{1}"', 'undetermined')
        self.assertFalse(any('local unchecked directive' in e['message'] for e in r['undetermined']))
        fallback = next(e for e in r['undetermined'] if 'inside interpolations' in e['message'])
        self.assertEqual(fallback['operation'], 'f"{1}"')

    def test_branch_budget_names_the_pending_fork_after_sibling_returns(self):
        # Five binary decisions form 63 search nodes. After 32 visits, the
        # entire true subtree of the first decision is complete. The next
        # pending path was forked at gate(1), several calls before gate(5).
        gates = '\n'.join(f'if gate({i}) {{}}' for i in range(1, 6))
        decl = 'gate :: fn(i: int) -> bool { i > 0 }\nvisit :: proc() {\n' + gates + '\n}'
        self.check('visit()', 'safe', declarations=decl)
        # Require a concrete pointer proof as well as the five forks.
        r = self.check('p:=new(int) or_panic; visit(); free(p)', 'undetermined', declarations=decl)
        e = next(e for e in r['undetermined'] if 'Branch budget' in e['message'])
        self.assertEqual((e['limit'], e['maximum']), ('executions', 32))
        self.assertEqual(e['operation'], 'gate(1)')
        self.assertEqual(e['call_chain'], ['main', 'visit'])

    def test_checked_fn_outcome_cannot_invent_a_witness(self):
        r = self.check('v := make([]int, 1); if never() { delete(v); delete(v) }', 'undetermined',
                       declarations='never :: fn() -> bool { false }')
        self.assertFalse(r['trace'])
        self.assertTrue(any('whether it returns' in e['message'] and e['pos']['line']==2 for e in r['undetermined']))
        self.assertTrue(any('Reachability' in e['message'] for e in r['undetermined']))

    def test_ignored_allocation_failure_branch_cannot_get_safe(self):
        r = self.check('v := make([]int, 2); w := make([]int, 1); if len(v) == 0 { delete(w); delete(w) }',
                       'undetermined')
        self.assertTrue(any('allocation failure' in e['message'] and e['pos']['line']==4 for e in r['undetermined']))

    def reviewed_sdk(self):
        version = subprocess.check_output(['odin', 'version'], text=True)
        known_host = (platform.system() in ('Darwin', 'Linux')
                      and platform.machine().lower() in ('arm64', 'aarch64', 'amd64', 'x86_64'))
        if not known_host or not any(':' + revision in version for revision in ('8169255', '537fac5')):
            self.skipTest('This configuration has no reviewed SDK startup profile')

    def test_native_package_initialization_and_threads(self):
        r = self.check('', 'undetermined', files={'native.odin': 'package main\n@(init) startup :: proc "contextless" () {}'})
        self.assertTrue(any(ends_at(e, 'native.odin') for e in r['undetermined']))

    def test_style_diagnostics_are_orthogonal_to_memory(self):
        self.check('', 'safe', flags=['-strict-style'])
        self.check('v := make([]int, 1); delete(v); _ = v[0]', 'unsafe', flags=['-strict-style'])

    def test_thread_type_does_not_start_workers(self):
        self.reviewed_sdk()
        declarations = 'import "core:thread"\nworker :: proc() { _ = size_of(thread.Thread) }'
        self.check('', 'safe', declarations=declarations)
        r = self.check('thread.start(nil)', 'undetermined', declarations=declarations)
        self.assertTrue(any('thread.start' in e['message'] for e in r['undetermined']))

    def test_sdk_output_and_arguments(self):
        self.reviewed_sdk()
        self.check('fmt.println(os.args[0]); fmt.println(os.args[1:])', 'safe',
                   declarations='import "core:os"\nimport "core:fmt"')
        for imp, body in [('import * "thor:basic"', 'print("Hello world")'),
                          ('import text "core:fmt"', 'text.println(2)'),
                          ('import "core:fmt" / println', 'println("plain", true)')]:
            with self.subTest(imp=imp):
                self.check(body, 'safe', declarations=imp)

    def test_output_after_release_and_after_changed_state(self):
        self.reviewed_sdk()
        r = self.check('v := make([]int,2); view := v[:]; fmt.println("ready"); delete(v); fmt.println(view)',
                       'unsafe', declarations='import "core:fmt"')
        self.assertIn('after its release', r['trace'][-1]['message'])
        empty = self.check('v := make([]int,2); view := v[:0]; delete(v); fmt.println(view)',
                           'undetermined', declarations='import "core:fmt"')
        self.assertFalse(empty['trace'])
        self.assertTrue(any('length is zero' in e['message'] for e in empty['undetermined']))
        self.check('v := make([]int,2); fmt.println(v); delete(v)', 'safe', declarations='import "core:fmt"')
        self.check('v := make([]int,1); fmt.println(os.args[99]); delete(v); delete(v)', 'undetermined',
                   declarations='import "core:os"\nimport "core:fmt"')
        self.check('os.args = nil; fmt.println(os.args)', 'undetermined', declarations='import "core:os"\nimport "core:fmt"')

    def test_source_overlay_and_configuration_invalidate_sdk_witness(self):
        self.reviewed_sdk()
        sdk = Path(subprocess.check_output(['odin', 'root'], text=True).strip())
        original = sdk / 'core/fmt/fmt_os.odin'
        replacement = self.root / 'fmt.odin'
        replacement.write_text(original.read_text() + '\n// changed snapshot\n')
        overlay = self.root / 'overlay.json'
        overlay.write_text(json.dumps({'Replace': {str(original): str(replacement)}}))
        body = 'fmt.println(1); v := make([]int,1); delete(v); delete(v)'
        for flags in (['--overlay', str(overlay)], ['-define:EXAMPLE=true'], ['-disable-assert']):
            with self.subTest(flags=flags):
                r = self.check(body, 'undetermined', declarations='import "core:fmt"', flags=flags)
                self.assertFalse(r['trace'])
                self.assertTrue(any('startup' in e['message'].lower() or 'initialization' in e['message'].lower()
                                    for e in r['undetermined']))

    def test_fixed_input_buffer_and_escape_boundary(self):
        self.reviewed_sdk()
        imports = 'import "core:os"\nimport "core:fmt"'
        body = '''
            buf: [64]byte
            n, err := os.read(os.stdin, buf[:])
            if err != nil { fmt.eprintln(err); return }
            text := string(buf[:n])
            fmt.println(text)
        '''
        self.check(body, 'safe', declarations=imports)
        self.check(body + '\nescaped = text', 'undetermined', declarations=imports + '\nescaped: string')
        self.check(body + '\n_ = &buf[0]', 'undetermined', declarations=imports)
        self.check('buf: [64]byte; n, err := os.read(os.stdout, buf[:]); _ = n; _ = err',
                   'undetermined', declarations=imports)
        self.check('buf := make([]byte,64); delete(buf); n, err := os.read(os.stdin,buf); _ = n; _ = err',
                   'undetermined', declarations=imports)

    def test_formatting_names_do_not_authorize_custom_calls(self):
        body = 'println(1)'
        bad = 'println :: proc(n: int) { v := make([]int, n); delete(v); _ = v[0] }'
        self.check(body, 'unsafe', declarations=bad)
        self.check('output.println(1)', 'unsafe', declarations='import output "output"',
                   files={'output/output.thor':'package output\n'+bad})
        self.check('v := make([]int,1); fmt.printf("%v",v); delete(v)', 'undetermined',
                   declarations='import "core:fmt"')

    def test_scalar_loop_invariant_and_disqualifying_operations(self):
        header = 'lo, hi: u64; hi = 1_000_000; for i in 0..<hi { if i > 5 { lo += square(i) } }; _ = lo'
        decl = 'square :: fn(x: u64) -> u64 { x*x }'
        self.check(header, 'safe', declarations=decl)
        self.check(header+'; p := new(int); _ = p', 'undetermined', declarations=decl)
        self.check('for i in 0..<4 { if i == 2 { v := make([]int,1); delete(v); _ = v[0] } }', 'unsafe')
        self.check('for i in 0..<3 { global = i }', 'undetermined', declarations='global: int')

    def test_comments_and_inert_global_have_no_startup_effect(self):
        self.check('', 'safe', declarations='// an executable starts below\n// documentation only\n\nglobal: u32 = 7')
        self.check('', 'safe', declarations='global: [4]int')
        self.check('', 'undetermined', declarations='@(init) setup :: proc "contextless" () { }')

    def test_directive_names_in_comments_and_strings_do_not_hide_witnesses(self):
        markers = '// #no_bounds_check\n_ = "#no_type_assert"; /* #run */ '
        self.check(markers, 'safe')
        self.check(markers + 'v := make([]int, 1); delete(v); _ = v[0]', 'unsafe')
        self.check('text := "#"; for i in 0..<100000 { _ = i }', 'safe')
        self.check('#no_bounds_check { _ = 1 }', 'undetermined')

    def test_fixed_values_enum_table_and_format_widths(self):
        self.reviewed_sdk()
        decl = ('import * "thor:basic"\nKind :: enum {one, two}\n'
                'Word :: distinct int\nRow :: struct { n: Word }\n'
                'odds :: [Kind]int{.one=3, .two=4}')
        body = ('rows: [2]Row; for &row, i in rows { row = {Word(odds[.one] + i)} }; '
                'width := len(f"{odds[.two]}"); for row in rows { print(f"{row.n:{width}}", end=" ") }')
        self.check(body, 'safe', declarations=decl)
        self.check('', 'safe', declarations='K :: enum {a, b}\nnames :> [K]string{.a="a", .b="b"}')
        self.check('rows: [2]Row; for &row in rows { save(&row) }', 'undetermined',
                   declarations=decl + '\nsaved: ^Row\nsave :: proc(p: ^Row) { saved = p }')
        self.check('rows: [2]Row; print(f"{rows[0].n:{width()}}")', 'undetermined',
                   declarations=decl + '\ncalls: int\nwidth :: proc() -> int { calls += 1; return calls }')
        self.check('', 'undetermined', declarations='Row :: struct { xs: []int }\nrows: [3]Row')
        for initializer in ('make_box()', 'Box{n=next()}'):
            with self.subTest(initializer=initializer):
                self.check('', 'undetermined', declarations='Box :: struct { n: int }\n'
                           'make_box :: proc "contextless" () -> Box { return {} }\n'
                           'next :: proc "contextless" () -> int { return 1 }\nvalue := ' + initializer)

    def test_big_owner_loop_and_cleanup_boundaries(self):
        self.reviewed_sdk()
        for typ in ('Integer', 'Rational'):
            for count in (0, 1, 1000000):
                with self.subTest(typ=typ, count=count):
                    self.check(f'a, b: {typ} = 0, 1; defer delete(a); defer delete(b); '
                               f'limit := {count}; for i in 0..<limit {{ a, b = b, a+b; print(f"{{a}}") }}',
                               'safe', declarations='import * "thor:basic"')
        for statements in ('defer delete(a); defer delete(a)', '{ defer delete(a) }; a = a + 1',
                           'defer delete(a); alias := &a; _ = alias'):
            with self.subTest(statements=statements):
                self.check('a: Integer = 1; ' + statements, 'undetermined')

    def test_plain_borrow_helpers_nested_repeated_and_aliased(self):
        declarations = ('Row :: struct { n: int }\n'
                        'increment :: proc(p: ^Row) { p.n += 1 }\n'
                        'alias :: increment\nforward :: proc(p: ^Row) { alias(p) }\n'
                        'read :: proc(p: ^Row) -> int { return p.n }')
        self.check('rows: [2]Row; for i in 0..<2 { forward(&rows[i]); forward(&rows[i]); '
                   '_ = read(&rows[i]) }', 'safe', declarations=declarations)
        self.check('rows: [2]Row; forward(nil)', 'undetermined', declarations=declarations)
        self.check('rows: [2]Row; leak(&rows[0])', 'undetermined', declarations=declarations +
                   '\nsaved: ^Row\nleak :: proc(p: ^Row) { saved = p }')
        self.check('r: Row; _ = expose(&r)', 'undetermined', declarations=declarations +
                   '\nexpose :: proc(p: ^Row) -> ^int { return &p.n }')
        self.check('r: Row; copy := increment; copy(&r)', 'undetermined', declarations=declarations)
        self.check('r: Row; recurse(&r)', 'safe', declarations=declarations +
                   '\nrecurse :: proc(p: ^Row) { if p.n > 0 { recurse(p) } }')

    def test_borrow_helper_with_math_alias_and_owned_formatted_text(self):
        self.reviewed_sdk()
        decl = ('import "core:fmt"\nimport "core:math"\nroot :: math.sqrt_f64\n'
                'Row :: struct { value: f64 }\n'
                'show :: proc(p: ^Row) { text := fmt.aprint(root(p.value)); defer delete(text); '
                'if len(text) > 0 { part := text[:1]; fmt.println(part) } }')
        self.check('rows: [3]Row; for i in 0..<3 { show(&rows[i]) }', 'safe', declarations=decl)
        for cleanup in ('defer delete(view)', 'delete(text); fmt.println(view)',
                        '{ defer delete(text) }; fmt.println(view)'):
            with self.subTest(cleanup=cleanup):
                self.check('text := fmt.aprint(42); view := text[:]; ' + cleanup, 'undetermined',
                           declarations='import "core:fmt"')
        self.check('rows: [2]Row; for i in 0..<2 { _ = root(rows[i].value) }', 'undetermined',
                   declarations='import "core:math"\nRow :: struct { value: f64 }\n'
                                'global: int\nroot :: proc(x: f64) -> f64 { global += 1; return x }')

    def reviewed_raylib(self):
        self.reviewed_sdk()
        # Check the installed SDK independently. A Git LFS pointer in a
        # source-only SDK is insufficient even when vet recognizes the source.
        sdk = Path(subprocess.check_output(['odin', 'root'], text=True).strip())
        profile = json.loads((base.ROOT/'rust/data/memory-raylib.json').read_text())
        arm = platform.machine().lower() in ('arm64', 'aarch64')
        if platform.system() == 'Darwin':
            archives = ['macos/libraylib.a', 'macos/libraygui-arm64.a' if arm else 'macos/libraygui.a']
        else:
            archives = ['linux-arm64/libraylib.a' if arm else 'linux/libraylib.a', 'linux/libraygui.a']
        reviewed = all(directory_matches(sdk/name, digest) for name, digest in profile['sources'].items())
        for name in archives:
            path = sdk/'vendor/raylib'/name
            reviewed = reviewed and path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == profile['archives'][name]['sha256']
        return reviewed

    def test_single_window_drawing_and_borrowed_literal_text(self):
        self.reviewed_sdk()
        decl = ('import rl "vendor:raylib"\n'
                'width :: proc(text: cstring) -> i32 { return rl.MeasureText(text, 12) }')
        create = 'rl.InitWindow(200, 200, "test"); '
        guard = 'if !rl.IsWindowReady() { return }; '
        draw = ('for !rl.WindowShouldClose() { rl.BeginDrawing(); rl.ClearBackground(rl.BLUE); '
                'if rl.IsMouseButtonPressed(.LEFT) { rl.DrawText("test", 3, 4, 12, rl.WHITE) }; '
                '_ = width("test"); rl.EndDrawing() }; ')
        reviewed = self.reviewed_raylib()
        self.check(create + guard + draw + 'rl.CloseWindow()', 'safe' if reviewed else 'undetermined', declarations=decl)
        cases = ((create + draw + 'rl.CloseWindow()', 'IsWindowReady'),
                 (create + guard + 'rl.EndDrawing(); rl.CloseWindow()', 'EndDrawing'),
                 (create + guard + 'rl.CloseWindow(); _ = rl.MeasureText("gone",12)', 'MeasureText'),
                 (create + guard + 'rl.BeginDrawing(); rl.ClearBackground(rl.WHITE); rl.CloseWindow()', 'CloseWindow'),
                 ('p := cstring("window"); rl.InitWindow(200,200,p); ' + guard + 'rl.CloseWindow()', None))
        for body, reason in cases:
            with self.subTest(body=body):
                result = self.check(body, 'undetermined', declarations=decl)
                if reason:
                    self.assertTrue(any(reason in e['message'] for e in result['undetermined']), result)
        self.check(create + guard + 'rl.BeginDrawing(); label(); rl.EndDrawing(); label(); rl.CloseWindow()',
                   'undetermined', declarations=decl + '\nlabel :: proc() { rl.DrawText("label", 2, 2, 10, rl.WHITE) }')
        self.check(create + guard + draw + 'rl.CloseWindow()', 'undetermined', declarations=decl,
                   flags=['-define:REVIEW_TEST=true'])

    def test_promoted_values_generic_helpers_and_switch_results(self):
        self.reviewed_sdk()
        declarations = """
import "core:fmt"
import "core:math"
Angle :: distinct f64
Label :: enum { above, below }
labels :> [Label]string{.above="above", .below="below"}
Pair :: struct { first, second: Angle }
positive :: proc(x: $T) -> bool { return x > 0 }
round_trip :: proc(x: $T/f64) -> T {
    x := f64(x)
    text := fmt.aprint(x)
    defer delete(text)
    switch text[:] { case "0": return T(0) }
    return T(x)
}
update :: proc(using p: ^Pair) {
    first, second = switch {
    case positive(first): second, round_trip(first)
    case positive(second): round_trip(second), first
    case: break
    }
}
print_pair :: proc(using pair: Pair) {
    which: Label = positive(first) ? .above : .below
    fmt.println(labels[which], math.PI, abs(second), sep="")
}
"""
        self.check('p := Pair{3,4}; for i in 0..<30 { update(&p); print_pair(p) }', 'safe',
                   declarations=declarations)

    def test_switch_checks_case_match_every_result_and_ternary_operand(self):
        decl = 'side :: proc() -> int { xs := make([]int,1); delete(xs); return xs[0] }'
        for statement in (
                'switch i { case side(): n = 1 }',
                'switch i { case 1: n = side() }',
                'n = switch i { case 2: side(); case: i }',
                'n = switch side() { case 2: i; case: 1 }',
                'n, m = switch { case i > 2: i, side(); case: break }',
                'n = i > 1 ? i : side()',
                'n = side() > 1 ? i : i',
        ):
            with self.subTest(statement=statement):
                self.check('n,m := 0,0; for i in 0..<30 { '+statement+' }; _ = n+m',
                           'undetermined', declarations=decl)

    def test_switch_body_still_consumes_the_shared_structural_budget(self):
        def program(count, selector):
            updates = '\n'.join(['n = n + i'] * count)
            return ('a: [2]bool; _=a[0]; n: int; for i in 0..<30 { switch ' + selector
                    + ' { case 1:\n' + updates + '\n} }; _ = n')

        # Concrete execution can now read the Boolean array. The first
        # selector visits the long arm once. The second visits it 15 times,
        # requiring the independent structural proof as well.
        self.check(program(1024, 'i'), 'safe')
        self.check(program(4, 'i%2'), 'safe')
        report = self.check(program(1024, 'i%2'), 'undetermined')
        limits = {e['limit']: e for e in report['undetermined'] if 'limit' in e}
        self.assertEqual(limits['execution_steps']['maximum'], 16384)
        budget = limits['structural_steps']
        self.assertEqual(budget['maximum'], 4096)
        self.assertIn('4,096-step budget', budget['message'])
        self.assertGreater(budget['pos']['line'], 4)
        self.assertEqual(budget['call_chain'], ['main'])

    def test_promotions_and_cached_generic_calls_preserve_reference_boundaries(self):
        cases = [
            ('R :: struct { data: []int }\nuse :: proc(using r: ^R) { _ = data[0] }',
             'r: R; use(&r)'),
            ('R :: struct { a: int }\nptr: ^int\nuse :: proc(using r: ^R) { ptr = &a }',
             'r: R; use(&r)'),
            ('use :: proc(x: $T) { _ = x }',
             'use(1); v:=make([]int,1); delete(v); use(v)'),
        ]
        for decl, body in cases:
            with self.subTest(decl=decl):
                self.check('for i in 0..<30 { '+body+' }', 'undetermined', declarations=decl)

    def test_window_state_switch_and_reaction_label(self):
        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = ('import rl "vendor:raylib"\nimport "core:time"\nimport "core:math/rand"\n'
                'ms :: time.duration_milliseconds\n'
                'width :: proc(s: cstring) -> i32 { return rl.MeasureText(s, 12) }')
        setup = 'rl.InitWindow(200,200,"test");\n// creation may fail\nif !rl.IsWindowReady() { return }; '
        loop = ('for !rl.WindowShouldClose() { rl.BeginDrawing(); switch rand.int63_max(3) { '
                'case 1: if rl.IsMouseButtonPressed(.LEFT) { break }; '
                'case: stamp := time.now(); s := rl.TextFormat("%.0f ms",ms(time.since(stamp))); '
                'rl.DrawText(s,width(s),2,12,rl.WHITE); _ = width(rl.TextFormat("%d",3)) }; '
                'rl.EndDrawing() }; rl.CloseWindow()')
        self.check(setup + loop, verdict, declarations=decl)
        for body in (
                loop,  # No InitWindow or readiness guard.
                setup + 'switch {case true: { rl.BeginDrawing(); if rl.IsMouseButtonPressed(.LEFT) { break }; rl.EndDrawing() } }; rl.CloseWindow()',
                setup + 's := rl.TextFormat("%d",1); delete(s); rl.CloseWindow()',
                's := rl.TextFormat("%d",1); rl.InitWindow(200,200,s); if !rl.IsWindowReady() {return}; rl.CloseWindow()',
                setup + '_ = width(rl.TextFormat("%v","arbitrary")); rl.CloseWindow()',
                setup + '_ = width(rl.TextFormat("%d",side())); rl.CloseWindow()',
        ):
            with self.subTest(body=body):
                self.check(body, 'undetermined', declarations=decl+'\nglobal: int\nside :: proc() -> int {global+=1;return global}')

    def test_fixed_board_helpers_enums_unions_and_results(self):
        decl = """Kind :: enum { first, last }
Kinds :: bit_set[Kind]
Moves :> #partial [Kind][2]int{.first={1, 2}}
Mask :: [4]bool
All :: Mask{0..=3=true}
Cell :: union{int, Mask}
Board :: [2]Cell
Boards :: [2]Board{{All, 1}, {2, All}}
swap :: proc(a, b: ^$T) { a^, b^ = b^, a^ }
walk :: proc(b: Board, depth: int) -> (out: Board, ok := false) {
    out = b
    clear_cell :: proc(board: ^Board) {
        index := 1
        switch &mask in board[0] {
        case int: return
        case Mask: mask[index] = false
        }
    }
    clear_cell(&out)
    if depth > 0 {
        child, valid := walk(out, depth-1)
        if valid { return child, true }
    }
    return out, true
}"""
        body = """for i in 0..<40 {
            b, ok := walk(Boards[i%2], 2)
            m := Moves[.first]
            swap(&m[0], &m[1])
            if ok && .first in Kinds({.first}) { _ = b[0] }
        }"""
        self.check(body, 'safe', declarations=decl)
        # A provisional recursive summary cannot hide a later unproved operation.
        self.check(body, 'undetermined', declarations='shared: int\n'+decl.replace(
            'return out, true', 'shared += 1; return out, true'))
        self.check(body, 'undetermined', declarations=decl.replace(
            'Cell :: union{int, Mask}', 'Cell :: union{int, Mask, []byte}').replace(
                'switch &mask', '#partial switch &mask').replace('Boards ::', 'Boards :>'))
        self.check('for i in 0..<40 { _ = scores[i%2] }', 'undetermined',
                   declarations='g: int\nf :: proc "contextless" () -> int {g+=1; return g}\nscores :> [2]int{0,f()}')

    def test_exclusive_dynamic_array_reset_and_iteration(self):
        decl = """P :: [2]int
make_points :: fn() -> [dynamic]P {
    points: [dynamic]P
    append(&points, P{3,4})
    return points
}"""
        setup = 'a := make_points(); b := make_points(); defer {delete(a); delete(b)}; '
        loop = 'for i in 0..<40 { BODY }'
        bodies = (
            'delete(a); delete(b); b=make_points(); a=make_points(); _=a[0]',
            'for &p in a { p += {1,1}; append(&b,p) }; for p,j in b { if p.x>0 { unordered_remove(&b,j); break } }',
            'if i>0 { delete(a); a=make_points() }; clear(&b); append(&b,a[0]); b[0]={2,3}',
        )
        for body in bodies:
            with self.subTest(body=body):
                self.check(setup+loop.replace('BODY',body), 'safe', declarations=decl)
        for body in (
                'delete(a); _=a[0]; a=make_points()',
                'delete(a); delete(a); a=make_points()',
                'delete(a); if i==1 {return}; a=make_points()',
                'if i==1 {delete(a)}',
                'delete(a); a=b',
                'alias := a; delete(a); a=make_points(); _=alias[0]',
                'view := a[:]; delete(a); a=make_points(); _=view[0]',
                'for &p in a { append(&a,p); p = {1,2} }',
                'for p in a { for q,j in a { unordered_remove(&a,j); break }; _=p }',
                'for p,j in a { unordered_remove(&a,j); _ = p }',
                'for p in a { delete(a); a=make_points(); _=p }',
                'defer delete(a)'):
            with self.subTest(body=body):
                self.check(setup+loop.replace('BODY',body), 'undetermined', declarations=decl)

    def test_frame_draws_and_borrowed_score(self):
        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = 'import rl "vendor:raylib"\nimport "core:fmt"\nGame :: struct{score:int}'
        setup = 'using rl; InitWindow(200,200,"test"); if !IsWindowReady() {return}; g: Game; '
        drawing = ('score := rl.TextFormat("%d",g.score); width := MeasureText(score,12); '
                   'DrawText(score,width,0,12,PINK); DrawCircle(20,20,5,GREEN)')
        self.check(setup+'BeginDrawing(); '+drawing+'; EndDrawing(); CloseWindow()', verdict, declarations=decl)
        for body in ('DrawCircle(20,20,5,GREEN); BeginDrawing(); EndDrawing()',
                     'DrawText("Game over",1,2,12,RED); BeginDrawing(); EndDrawing()',
                     'BeginDrawing(); buf:[16]byte; fmt.bprintf(buf[:],"%d",g.score); '
                     'DrawText(cstring(&buf[0]),1,2,12,RED); EndDrawing()',
                     'for !WindowShouldClose() { BeginDrawing(); u: U; _=u.(int) or_continue; EndDrawing() }'):
            with self.subTest(body=body):
                self.check(setup+body+'; CloseWindow()', 'undetermined', declarations=decl+'\nU :: union{int,bool}')

    def test_computed_window_dimensions_use_checked_integer_constants(self):
        safe = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = ('import rl "vendor:raylib"\nGRID :: 100\nTILES :: 4\nPAD :: GRID / 10\n'
                'W :: GRID * TILES + PAD\nH :: GRID * (TILES + 1)\n')
        for expr, extra, expected in (
                ('W, H', '', safe), ('(W-W)+1, 4_096', '', safe),
                ('W+(-410), H', '', 'undetermined'), ('W, 4_096 + 1', '', 'undetermined'),
                ('100 / -3 + 34, 16 % 5', '', safe),
                ('w, H', 'w: i32 = 100', 'undetermined'),
                ('i32(tiny + 1), H', 'tiny: u8 = 255', 'undetermined'),
                ('width(), H', 'width :: proc() -> i32 {return 410}', 'undetermined')):
            with self.subTest(expr=expr):
                result = self.check(f'rl.InitWindow({expr},"puzzle"); if !rl.IsWindowReady() {{return}}; rl.CloseWindow()',
                                    expected, declarations=decl+extra)
                if expected == 'undetermined' and safe == 'safe':
                    self.assertTrue(any('1..=4096' in r['message'] for r in result['undetermined']))

    def test_puzzle_board_copy_preserves_later_witness_and_excludes_references(self):
        board = ('N :: 4\nBoard :: [N][N]i8\nSOLVED :> Board{'
                 '{1,2,3,4},{5,6,7,8},{9,10,11,12},{13,14,15,0}}')
        body = 'board := SOLVED; copy := board; _=copy; '
        self.check(body, 'safe', declarations=board)
        unsafe = 'v := make([]int, 1); delete(v); _ = v[0]'
        for flags in ((), ('-disable-assert',)):
            with self.subTest(flags=flags):
                r = self.check(body + unsafe, 'unsafe', declarations=board, flags=flags)
                self.assertIn('release', r['trace'][-1]['message'].lower())
        for decl in ('board := [2][2]int{{1,2},{3,4}}',
                     'n := 1\nboard :> [2]^int{&n,&n}',
                     'mk :: proc "contextless" () -> [1]int { return {1} }\nboard :> mk()'):
            with self.subTest(decl=decl):
                self.check('copy := board; _ = copy; '+unsafe, 'undetermined', declarations=decl)

    def test_puzzle_dimensions_and_board_copy_in_native_builds(self):
        self.source.write_text("""package main
import "core:fmt"
TILES :: 4
GRID :: 100
WIDTH :: GRID*TILES + GRID/10
HEIGHT :: GRID*(TILES+1)
N :: WIDTH/GRID
Board :: [N][N]i8
SOLVED :> Board{{1,2,3,4},{5,6,7,8},{9,10,11,12},{13,14,15,0}}
main :: proc() {
    board := SOLVED
    board[3][3] = 12
    fmt.println(WIDTH, HEIGHT, board[3][3], SOLVED[3][3])
}
""")
        for flags in ((), ('-disable-assert',), base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', 'run', flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), '410 500 12 0')

    def test_puzzle_frame_helper_checks_early_returns_nested_calls_and_defaults(self):
        safe = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = ('import rl "vendor:raylib"\nimport "core:os"\nBoard :: [2][2]i8\n'
                'Move :: struct { dx: i8 }\nsolving := false\n'
                'render :: proc(board: ^Board, m := Move{}, active := solving) { BODY }')
        run = ('rl.InitWindow(100,100,"puzzle"); if !rl.IsWindowReady() {return}; b:Board; '
               'render(&b); rl.CloseWindow()')
        draw = ('if rl.WindowShouldClose() do os.exit(0); solving = active; rl.BeginDrawing(); '
                'text: cstring > solving ? "Stop" : "Solve"; '
                'rl.DrawText(text,0,0,12,rl.BLACK); rl.EndDrawing()')
        self.check(run, safe, declarations=decl.replace('BODY',draw))
        for body in ('rl.BeginDrawing(); if active do return; rl.EndDrawing()',
                     'rl.BeginDrawing()', 'rl.EndDrawing(); rl.BeginDrawing()',
                     'rl.BeginDrawing(); nested(); rl.EndDrawing()',
                     'p := &solving; p^ = true', 'solving = read_and_change()'):
            with self.subTest(body=body):
                result = self.check(run, 'undetermined', declarations=decl.replace('BODY',body)+
                                    '\nnested :: proc() {rl.EndDrawing(); rl.BeginDrawing()}\n'
                                    'counter: int\nread_and_change :: proc() -> bool {counter += 1; return true}')
                self.assertTrue(any('render' in r.get('call_chain', []) for r in result['undetermined']))
        self.check(run, 'undetermined', declarations=decl.replace('BODY',draw).replace('active := solving',
                   'active := external_flag')+'\nexternal_flag: bool')

    def test_recursive_board_borrow_rechecks_arguments_and_following_operations(self):
        decl = ('Board :: [4][4]i8\nstart :> Board{}\n'
                'input :: proc(b:^Board) {if b[0][0] == 0 {move(b)}}\n'
                'move :: proc(b:^Board) {b[0][0]=1; input(b)}')
        self.check('b := start; input(&b)', 'safe', declarations=decl)
        for change in ('input(nil)', 'input(b); _ = rawptr(b)', 'input(b); escaped = b'):
            with self.subTest(change=change):
                extra = '\nescaped: ^Board' if 'escaped' in change else ''
                self.check('b := start; input(&b)', 'undetermined',
                           declarations=decl.replace('b[0][0]=1; input(b)', 'b[0][0]=1; ' + change) + extra)

    def test_flag_guard_and_cached_calls_distinguish_manual_and_animated_moves(self):
        self.reviewed_sdk()
        decl = ('Board :: [2]int\nsolving := false\n'
                'set :: proc() {solving=true}\n'
                'observe :: proc(b:^Board) {b[0] += 1}\n'
                'move :: proc(b:^Board) {observe(b); if solving {BAD}; b[1] += 1}\n')
        bad = '_ = rawptr(b)'
        decl = decl.replace('BAD', bad)
        self.check('b:Board; if solving do return; move(&b)', 'safe', declarations=decl)
        for body in ('solving=false; move(&b); solving=true; move(&b)',
                     'set(); solving=false; move(&b); set(); move(&b)',
                     'solving=false; if b[0]==0 {set()}; move(&b)',
                     'solving=false; switch b[0] {case 0: set()}; move(&b)',
                     'solving=true; {solving := false; if solving do return}; move(&b)'):
            with self.subTest(body=body):
                self.check('b:Board; '+body, 'undetermined', declarations=decl)
        self.check('b:Board; if !solving {move(&b)}', 'safe', declarations=decl)

    def test_conditional_stale_read_requires_a_verified_guard(self):
        decl = ('solving := false\ncheck_rows :: proc() {if solving {'
                'row:=make([]int,1); delete(row); _=row[0]}}')
        self.check('solving=false; check_rows()', 'safe', declarations=decl)
        # Concrete execution currently stops at the global store. The
        # structural proof must still decline the reachable invalid read.
        self.check('solving=true; check_rows()', 'undetermined', declarations=decl)

    def test_reuse_across_multiple_recursive_call_sites(self):
        # 64 call sites can share a proof conditional on walk finishing.
        # Rechecking the step body at each site exceeds the 4,096-step limit.
        calls = '\n'.join(['advance(b, depth)'] * 64)
        updates = '\n'.join(['b[0] += 1'] * 28)
        decl = f"""Board :: [2]int
walk :: proc(b:^Board, depth:int) {{
    if depth <= 0 do return
    {calls}
    AFTER
}}
step :: proc(b:^Board, depth:int) {{
    {updates}
    walk(b, depth-1)
}}
advance :: step
"""
        main = 'b:Board; for i in 0..<40 {walk(&b,i%2)}'
        for flags in ((), ('-disable-assert',)):
            self.check(main, 'safe', declarations=decl.replace('AFTER', ''), flags=flags)
        for operation in ('advance(nil, depth)', '_ = rawptr(b)'):
            with self.subTest(operation=operation):
                result = self.check(main, 'undetermined', declarations=decl.replace('AFTER', operation))
                reason = result['undetermined'][0]
                self.assertIn('walk', reason['call_chain'])
                self.assertNotIn('budget', reason['message'])

    def test_reused_helper_tracks_transitive_guards_and_writes(self):
        decl = """gate := false
extra := false
check :: proc(b:^[2]int) { if gate { _ = rawptr(b) }; b[0]+=1 }
wrapper :: proc(b:^[2]int) { check(b) }
set :: proc(b:^[2]int) { gate=true; b[1]+=1 }
"""
        prefix = 'b:[2]int; gate=false; extra=false; wrapper(&b); extra=true; wrapper(&b); '
        self.check(prefix, 'safe', declarations=decl)
        for tail in ('gate=true; wrapper(&b)', 'set(&b); gate=false; set(&b); wrapper(&b)'):
            with self.subTest(tail=tail):
                result = self.check(prefix+tail, 'undetermined', declarations=decl)
                self.assertEqual(result['undetermined'][0]['call_chain'][-2:], ['wrapper', 'check'])

    def test_reused_proof_checks_effects_in_argument_expressions(self):
        decl = """gate := false
enable :: proc() -> int { gate=true; return 0 }
read :: proc(b:^[2]int, index:int) { if gate { _=rawptr(b) }; _=b[index] }
fetch :: read
"""
        prefix = 'b:[2]int; gate=false; fetch(&b,0); '
        self.check(prefix+'read(&b,1)', 'safe', declarations=decl)
        result = self.check(prefix+'read(&b,enable())', 'undetermined', declarations=decl)
        reason = result['undetermined'][0]
        self.assertEqual(reason['operation'], 'rawptr(b)')
        self.assertEqual(reason['call_chain'][-1], 'read')

    def test_forwarded_literal_uses_resolved_parameter(self):
        decl = """leaf :: proc(b:^[2]int, inspect:bool) { if inspect { _=rawptr(b) }; b[0]+=1 }
relay :: proc(b:^[2]int, inspect:=false) { leaf(b,inspect) }
alias :: relay
"""
        prefix = 'b:[2]int; for i in 0..<40 {alias(&b)}; '
        self.check(prefix, 'safe', declarations=decl)
        for tail in ('alias(&b,true)', 'alias(&b,b[0]>0)'):
            with self.subTest(tail=tail):
                self.check(prefix+tail, 'undetermined', declarations=decl)
        shadow = decl.replace('leaf(b,inspect)', '{inspect := b[0]>0; leaf(b,inspect)}')
        self.check(prefix, 'undetermined', declarations=shadow)

    def test_recursive_call_forgets_unproved_flag_effects(self):
        decl = ('Board :: [2]int\nsolving := false\n'
                'a :: proc(b:^Board) {if b[0]==0 {b[0]=1; cycle(b)} else {solving=true}}\n'
                'cycle :: proc(b:^Board) {a(b); if solving {_ = rawptr(b)}}')
        result = self.check('b:Board; solving=false; a(&b)', 'undetermined', declarations=decl)
        self.assertTrue(any('cycle' in r.get('call_chain', []) and 'rawptr' in r['operation']
                            for r in result['undetermined']), result)

    def test_flag_capacity_falls_back_to_unknown(self):
        flags = '\n'.join(f'flag_{i} := false' for i in range(65))
        setup = '; '.join(f'flag_{i}=false' for i in range(65))
        decl = flags+'\ninspect :: proc(b:^[2]int) {if flag_64 {_ = rawptr(b)}}'
        self.check('b:[2]int; '+setup+'; flag_64=true; inspect(&b)', 'undetermined', declarations=decl)

    def test_flag_loop_accounts_for_post_continue_and_break(self):
        decl = ('Board :: [2]int\nsolving := false\n'
                'read :: proc(b:^Board) {if solving {_ = rawptr(b)}; b[0] += 1}')
        for loop in ('for i in 0..<2 {read(&b); solving=true}',
                     'for i:=0; i<2; i+=1 {read(&b); solving=true; continue}',
                     'for i in 0..<2 {solving=true; break}; read(&b)',
                     'for ; !solving; solving=true {continue}; read(&b)'):
            with self.subTest(loop=loop):
                self.check('b:Board; solving=false; '+loop, 'undetermined', declarations=decl)
        self.check('b:Board; solving=false; for i in 0..<2 {read(&b)}', 'safe', declarations=decl)

    def test_nested_input_preserves_window_and_live_board_on_every_exit(self):
        expected = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = ('import rl "vendor:raylib"\nBoard :: [2]int\nsolving := false\n'
                'frame :: proc(b:^Board) {rl.BeginDrawing(); b[0]+=1; rl.EndDrawing()}\n'
                'input :: proc(b:^Board) {if solving {if b[0]>0 do return; b[0]=1; move(b); POLLED} '
                'else {move(b)}}\n'
                'move :: proc(b:^Board) {if solving {input(b)}; frame(b)}')
        run = ('rl.InitWindow(100,100,"test"); if !rl.IsWindowReady() {return}; b:Board; '
               'solving=false; input(&b); solving=true; move(&b); rl.CloseWindow()')
        self.check(run, expected, declarations=decl.replace('POLLED','b[1]+=1'))
        for after in ('rl.EndDrawing()', 'rl.BeginDrawing(); if solving do return; rl.EndDrawing()',
                      '_ = rawptr(b)', 'input(nil)'):
            with self.subTest(after=after):
                r = self.check(run, 'undetermined', declarations=decl.replace('POLLED',after))
                if expected == 'safe':
                    self.assertTrue(any('input' in e.get('call_chain', []) for e in r['undetermined']), r)
        # A cached summary for a ready window cannot close an inherited frame.
        self.check(run.replace('solving=true; move(&b)', 'rl.BeginDrawing(); move(&b); rl.EndDrawing()'),
                   'undetermined', declarations=decl.replace('POLLED','b[1]+=1'))

    def test_recursive_borrow_native_configurations(self):
        self.source.write_text("""package main
import "core:fmt"
Board :: [2]int
solving := false
move :: proc(b:^Board) { b[0]+=1; if solving do input(b); b[1]+=1 }
input :: proc(b:^Board) { if b[0]>=4 do return; move(b) }
main :: proc() {
    b:Board
    move(&b)
    solving=true
    input(&b)
    fmt.println(b[0], b[1])
}
""")
        for flags in ((), ('-disable-assert',), base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', 'run', flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), '4 4')

    def test_deferred_fps_uses_a_live_window_on_each_exit(self):
        reviewed = self.reviewed_raylib()
        expected = 'safe' if reviewed else 'undetermined'
        defs = 'import rl "vendor:raylib"\nFPS :: 720\nflag := false\n'
        start = 'rl.InitWindow(80,80,"test"); if !rl.IsWindowReady() {return}; '
        stop = 'rl.CloseWindow()'
        helper = ('adjust :: proc(test:bool) { defer if !test do rl.SetTargetFPS(FPS); '
                  'if test do return; rl.SetTargetFPS(360) }')
        self.check(start+'adjust(flag); rl.BeginDrawing(); adjust(false); rl.EndDrawing(); '+stop,
                   expected, declarations=defs+helper)
        self.check(start+'{ defer if flag {rl.SetTargetFPS(FPS)}; flag=true }; '+stop,
                   expected, declarations=defs)
        self.check(start+'{ using rl; defer SetTargetFPS(FPS) }; '+stop, expected, declarations=defs)
        for body, needle in (
                ('defer if flag do rl.SetTargetFPS(FPS); '+start+stop, 'live window'),
                (start+'defer if flag do rl.SetTargetFPS(FPS); flag=true; '+stop, 'before a deferred'),
                (start+stop+'; defer rl.SetTargetFPS(FPS)', 'live window'),
                (start+'{defer rl.SetTargetFPS(0)}; '+stop, 'fixed rate'),
                (start+'{defer rl.SetTargetFPS(4097)}; '+stop, 'fixed rate'),
                (start+'{hz:i32=60; defer rl.SetTargetFPS(hz); hz=0}; '+stop, 'fixed rate'),
                (start+'{defer if change() do rl.SetTargetFPS(60)}; '+stop, None),
                (start+'{defer rl.CloseWindow(); defer rl.SetTargetFPS(FPS)}; '+stop, None),
                (start+'{defer if flag do SetTargetFPS(FPS)}; '+stop, None)):
            with self.subTest(body=body):
                extra = ('change :: proc() -> bool {flag=true; return flag}\n'
                         'SetTargetFPS :: proc(n:i32) {flag=true}')
                result = self.check(body, 'undetermined', declarations=defs+extra)
                if needle and reviewed:
                    self.assertTrue(any(needle in e['message'] for e in result['undetermined']), result)

    def test_conditional_fps_defer_observes_exit_state_in_native_builds(self):
        # Record the setter calls directly. A wall-clock frame-rate measurement
        # cannot distinguish a missed reset from scheduler jitter.
        self.source.write_text("""package main
import "core:fmt"
rates: [8]int
count: int
set_rate :: proc(rate:int) { rates[count]=rate; count+=1 }
adjust :: proc(test, early:bool) {
    if !test do set_rate(360)
    defer if !test do set_rate(720)
    if early do return
    set_rate(90)
}
changed_guard :: proc() {
    skip := true
    defer if !skip do set_rate(60)
    skip = false
}
main :: proc() {
    adjust(false,true)
    adjust(false,false)
    adjust(true,true)
    adjust(true,false)
    changed_guard()
    expected := [8]int{360,720,360,90,720,90,60,0}
    if count!=7 || rates!=expected { panic("deferred rate order") }
    fmt.println(count)
}
""")
        for flags in ((), ('-disable-assert',), base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), '7')

    def test_literal_animation_argument_is_part_of_the_summary(self):
        defs = ('mode := false\nBoard :: [2]int\n'
                'move :: proc(b:^Board, animate:=mode) { if animate {_ = rawptr(b)}; b[0]+=1 }')
        self.check('b:Board; move(&b, animate=false); move(&b,false)', 'safe', declarations=defs)
        self.check('b:Board; move(&b)', 'safe', declarations=defs.replace('animate:=mode', 'animate:bool=false'))
        for body in ('move(&b,false); move(&b,true)', 'move(&b,false); move(&b,mode)',
                     'move(&b,false); move(&b)', 'move(&b,true); move(&b,false)'):
            with self.subTest(body=body):
                self.check('b:Board; '+body, 'undetermined', declarations=defs)
        # A recursive call has its own parameter. The outer false cannot mask an inner true.
        self.check('b:Board; move(&b,false)', 'undetermined',
                   declarations=defs.replace('b[0]+=1', 'if !animate do move(b,true)'))
        self.check('b:Board; move(&b,false)', 'undetermined',
                   declarations=defs.replace('if animate {', '{animate := mode; if animate {')
                                    .replace('; b[0]+=1', '}; b[0]+=1'))

    def test_any_int_round_trip_and_assertion_operands(self):
        self.reviewed_sdk()
        decl = ('import "core:math/rand"\n'
                'pick :: proc(#any_int lo, hi:int) -> i8 { assert(int(i8(lo)) == lo); '
                'assert(int(i8(hi)) == hi, "high"); return i8(rand.int_range(lo, hi)) }\n'
                'alias :: pick')
        run = 'for i in 0..<40 { _ = alias(i16(-8),u8(4)) }'
        self.check(run, 'safe', declarations=decl)
        for modified in (decl.replace('i8(hi)) == hi', 'i8(effect(hi))) == hi')
                             +'\ncounter:int\neffect :: proc(n:int)->int {counter+=1; return n}',
                         decl.replace('"high"', 'msg()')+'\nmsg :: proc() -> string {return "high"}',
                         decl.replace('return i8(rand', 'copy := lo; _ = rawptr(&copy); return i8(rand'),
                         decl.replace('return i8(rand', '#no_bounds_check { a:[1]int; _=a[lo] }; return i8(rand'),
                         decl.replace('rand.int_range(lo, hi)', 'rand.int_range(lo, hi, context.random_generator)')):
            with self.subTest(modified=modified):
                self.check(run, 'undetermined', declarations=modified)
        # A guard on a truncated value is not evidence that a window rate is in range.
        if self.reviewed_raylib():
            self.check('rl.InitWindow(80,80,"test"); if !rl.IsWindowReady() {return}; rate(256); rl.CloseWindow()',
                       'undetermined', declarations='import rl "vendor:raylib"\n'
                       'rate :: proc(#any_int n:int) { assert(int(i8(n))==n); rl.SetTargetFPS(i32(n)) }')

    def test_narrowing_proof_never_assumes_elidable_assertions(self):
        decl = ('flag := false\nconvert :: proc(#any_int n:int) -> i8 { '
                'assert(int(i8(n))==n); return i8(n) }')
        for flags in ((), ('-disable-assert',)):
            with self.subTest(flags=flags):
                self.check('flag=true; _=convert(i32(257))', 'safe', declarations=decl, flags=flags)
                # Even if the assert would trap, no proof of a safe continuation
                # is manufactured from its condition.
                bad = decl.replace('return i8(n)', 'slot:=make([]int,1); delete(slot); _=slot[0]; return i8(n)')
                self.check('flag=true; _=convert(i32(1))', 'undetermined', declarations=bad, flags=flags)

    def test_shuffle_narrowing_move_and_conditional_frame_together(self):
        self.reviewed_sdk()
        decl = ('import "core:math/rand"\nGrid :: [4][4]i8\n'
                'step :: proc(#any_int lo,hi:int) -> i8 {assert(int(i8(hi))==hi); '
                'return i8(rand.int_range(lo,hi))}\n'
                'move :: proc(b:^Grid, x:i8, animate:bool) -> bool { b[0][x]+=1; '
                'if animate {_=rawptr(b)}; return true }\n'
                'shuffle :: proc(b:^Grid) {for _ in 0..<100 { x:=step(1,4); '
                'ok:=move(b,x,animate=false); assert(ok,"move") }}')
        self.check('g:Grid; shuffle(&g)', 'safe', declarations=decl)
        self.check('g:Grid; shuffle(&g)', 'undetermined', declarations=decl.replace('animate=false', 'animate=true'))

    def test_integer_narrowing_with_and_without_native_assertions(self):
        self.source.write_text("""package main
import "core:math/rand"
import "core:fmt"
pick :: proc(#any_int lo, hi:int) -> i8 {
    assert(int(i8(lo)) == lo)
    assert(int(i8(hi)) == hi)
    return i8(rand.int_range(lo, hi))
}
main :: proc() {
    low := pick(i16(-128), i16(-127))
    high := pick(u8(126), u8(127))
    if low != -128 || high != 126 { panic("wrong endpoint") }
    for _ in 0..<100 {
        step := pick(1,4)
        if step < 1 || step >= 4 { panic("invalid shuffle step") }
    }
    when ODIN_DISABLE_ASSERT {
        wrapped := pick(257, 258)
        if wrapped != 1 { panic("elided round-trip assertion") }
    }
    fmt.println(low, high)
}
""")
        for flags in ((), ('-disable-assert',), base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', 'run', flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), '-128 126')

    def test_numeric_assertion_checks_its_formatter_and_elided_operands(self):
        self.reviewed_sdk()
        decl = ('import "core:fmt"\nreport :: proc(n:i8) { fmt.assertf(false,"missing %v",n) }')
        for flags in ((), ('-disable-assert',)):
            with self.subTest(flags=flags):
                self.check('report(1)', 'undetermined' if flags else 'safe', declarations=decl, flags=flags)
                self.check('report(1)', 'undetermined', declarations=decl.replace('"missing %v",n',
                           '"missing %v",effect(n)')+'\ncounter: int\n'
                           'effect :: proc(n:i8) -> i8 {counter += 1; return n}', flags=flags)

    def test_local_formatted_labels_match_the_three_game_patterns(self):
        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = ('import rl "vendor:raylib"\nimport "core:fmt"\n'
                'Board :: [4][4]i8\nNode :: struct {dist: int}\n'
                'tile :: proc(g: ^Board, x, y: int) { buf: [8]byte; fmt.bprint(buf[:], g[y][x]); '
                'rl.DrawText(cstring(&buf[0]),0,0,12,rl.BLACK) }\n'
                'distance :: proc(node: Node, animate: bool) { buf: [32]byte; '
                'label, color, pad, fontSize := cstring(&buf[0]), rl.GRAY, [2]int{7,7}, i32(20); if node.dist == max(int) { '
                'label = animate ? " " : "x" } else do fmt.bprintf(buf[:], "%d", node.dist); '
                'pad.x += int(rl.MeasureText(label,12)); rl.DrawText(label,i32(pad.x),fontSize,12,color) }\n'
                'pen :: proc(thickness:f32) { buf: [64]u8; fmt.bprintf(buf[:],"Pen size: %v",thickness); '
                'rl.DrawText(cstring(&buf[0]),0,0,12,rl.BLACK) }')
        setup = 'rl.InitWindow(100,100,"test"); if !rl.IsWindowReady() {return}; rl.BeginDrawing(); '
        for body in ('g: Board; tile(&g,1,2)', 'n: Node; distance(n,true)', 'pen(f32(2))'):
            with self.subTest(body=body):
                self.check(setup + body + '; rl.EndDrawing(); rl.CloseWindow()', verdict, declarations=decl)

    def test_formatted_label_requires_a_zero_byte_on_every_path(self):
        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = 'import rl "vendor:raylib"\nimport "core:fmt"'
        setup = 'rl.InitWindow(100,100,"test"); if !rl.IsWindowReady() {return}; '
        consume = 'rl.MeasureText(cstring(&buf[0]),12)'
        for size, op, expected in (
                (5, 'fmt.bprint(buf[:], i8(-128))', verdict),
                (4, 'fmt.bprint(buf[:], i8(-128))', 'undetermined'),
                (5, 'fmt.bprintf(buf[:],"X%d",i8(-128))', 'undetermined'),
                (3, 'fmt.bprintf(buf[:],"%d",1234)', 'undetermined'),
                (5, 'fmt.bprint(buf[:], 1234)', verdict),
                (4, 'fmt.bprint(buf[:len(buf)-1],i8(-128))', verdict),
                (4, 'fmt.bprint(buf[:3],i8(-128))', verdict),
                (5, 'fmt.bprint(buf[:], 1234); buf[4] = 65', 'undetermined'),
                (5, 'a := buf[:]; fmt.bprint(buf[:], 1234); a[4] = 65', 'undetermined'),
                (5, 'fmt.bprint(buf[:],1234); if rl.WindowShouldClose() {buf[4]=65}', 'undetermined'),
                (5, 'for !rl.WindowShouldClose() {fmt.bprint(buf[:],1234); _ = READ; buf[4]=65}', 'undetermined'),
                (5, 'fmt.bprintf(buf[:],"%04d",1234)', 'undetermined'),
                (5, 'fmt.bprintf(buf[:],"%d",f32(1))', 'undetermined'),
                (5, 'fmt.bprint(buf[:],1234); x := &buf[4]; x^ = 65', 'undetermined'),
                (5, 'fmt.bprint(buf[:],1234); rl.SetWindowTitle(cstring(&buf[0]))', 'undetermined'),
                (5, 'fmt.bprint(buf[1:],1234)', 'undetermined'),
                (5, 'fmt.bprint(buf[:],1234); clear_it(buf[:])', 'undetermined'),
                (5, 'fmt.bprint(buf[:],1234); cb := cstring(&buf[0]); rl.SetWindowTitle(cb)', 'undetermined'),
        ):
            with self.subTest(size=size,op=op):
                body = f'buf: [{size}]byte; ' + op.replace('READ', consume) + '; _ = ' + consume
                self.check(setup + body + '; rl.CloseWindow()', expected,
                           declarations=decl+'\nclear_it :: proc(b: []byte) { b[len(b)-1] = 65 }')

    def test_numeric_label_capacity_boundaries(self):
        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = 'import rl "vendor:raylib"\nimport "core:fmt"\n'
        for typ, width in [('u8', 3), ('i16', 6), ('u16', 5), ('i32', 11), ('u32', 10),
                           ('i64', 20), ('u64', 20), ('f32', 24), ('f64', 32)]:
            verb = '%v' if typ.startswith('f') else '%d'
            for capacity, expected in ((width + 1, 'undetermined'), (width + 2, verdict)):
                with self.subTest(typ=typ, capacity=capacity):
                    helper = (f'label :: proc(n:{typ}) {{ buf: [{capacity}]byte; '
                              f'fmt.bprintf(buf[:], "{verb}!", n); _ = rl.MeasureText(cstring(&buf[0]),12) }}')
                    self.check('rl.InitWindow(100,100,"test"); if !rl.IsWindowReady() {return}; '
                               f'label({typ}(1)); rl.CloseWindow()', expected, declarations=decl+helper)

    def test_label_contract_checks_writer_identity_and_retained_titles(self):
        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = 'import rl "vendor:raylib"\nimport "core:fmt"'
        setup = 'rl.InitWindow(100,100,"test"); if !rl.IsWindowReady() {return}; '
        read = '_ = rl.MeasureText(cstring(&buf[0]),12); rl.CloseWindow()'
        both = ('title:[32]byte; title_text := fmt.bprintf(title[:len(title)-1],"mode %d",3); '
                'title[len(title_text)] = 0; rl.SetWindowTitle(cstring(&title[0])); ')
        self.check(setup + both + 'buf:[5]byte; fmt.bprint(buf[:],1234); ' + read, verdict, declarations=decl)
        packet = self.check(setup + 'buf:[4]byte; fmt.bprint(buf[:],1234); ' + read,
                            'undetermined', declarations=decl)
        self.assertTrue(any(e.get('operation') == 'fmt.bprint(buf[:],1234)' and 'NUL' in e['message']
                            for e in packet['undetermined']))
        self.check(setup + 'buf:[5]byte; fake.bprint(buf[:],1234); ' + read, 'undetermined',
                   declarations=decl+'\nimport "fake"', files={'fake/fake.thor':
                   'package fake\nbprint :: proc(b: []byte, n: int) { b[len(b)-1] = 65 }'})

    def test_local_formatting_leaves_the_measured_byte_in_native_builds(self):
        self.source.write_text("""package main
import "core:fmt"
main :: proc() {
    tile: [5]u8
    a := fmt.bprint(tile[:], min(i8))
    distance: [32]byte
    b := fmt.bprintf(distance[:], "%d", min(int))
    if a != "-128" || tile[4] != 0 || len(b) >= len(distance) || distance[len(distance)-1] != 0 { panic("integer width") }
    patterns := [6]u32{0x7f7fffff, 0xff7fffff, 1, 0x80000001, 0x7f800000, 0x7fc00000}
    for bits in patterns {
        pen: [64]byte
        c := fmt.bprintf(pen[:], "Pen size: %v", transmute(f32)bits)
        if len(c) <= 10 || len(c) > 34 || pen[len(pen)-1] != 0 { panic("float width") }
    }
    full: [4]byte
    d := fmt.bprint(full[:], min(i8))
    if len(d) != 4 || full[3] != '8' { panic("exact fill") }
    fmt.println("ok")
}
""")
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), 'ok')

    def test_score_format_and_final_array_cleanup_at_runtime(self):
        if not self.reviewed_raylib():
            self.skipTest('Native test needs the reviewed Raylib archives')
        self.source.write_text("""package main
import "core:fmt"
import rl "vendor:raylib"
points :: fn() -> [dynamic]int {a:[dynamic]int; append(&a,7); return a}
play :: proc() {
    a:=points()
    defer delete(a)
    for i in 0..<4 {delete(a); a=points(); a[0]+=i}
    fmt.println(a[0])
}
main :: proc() {
    scores := [3]i64{min(i64), max(i64), 0}
    for n in scores { fmt.println(string(rl.TextFormat("%d",n))) }
    play()
}
""")
        for flags in ((), ('-disable-assert',), base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', 'run', flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), ['-9223372036854775808','9223372036854775807','0','10'])

    def test_game_constants_labels_and_format_contracts(self):
        self.reviewed_sdk()
        decl = ('import "core:fmt"\nimport "core:math" / tan, TAU\n'
                'slope :: #run tan(f32(TAU / 6))')
        self.check('for i in 0..<40 { fmt.printfln("point {%v, %v}", i, slope) }', 'safe',
                   declarations=decl)
        self.check('for i in 0..<40 { fmt.printfln("%p", i) }', 'undetermined', declarations=decl)

        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = 'import rl "vendor:raylib"'
        window = ('rl.InitWindow(120,120,"test"); if !rl.IsWindowReady() {return}; '
                  'labels := []cstring{"0","1"}; for !rl.WindowShouldClose() { '
                  'i := rl.GetRandomValue(0,1); rl.BeginDrawing(); '
                  'rl.DrawText(labels[i],1,2,12,rl.GREEN); rl.EndDrawing() }; rl.CloseWindow()')
        self.check(window, verdict, declarations=decl)
        self.check(window.replace('Value(0,1)', 'Value(1,0)'), 'undetermined', declarations=decl)
        self.check(window.replace('i :=', 'buf: [2]byte; labels[0] = cstring(&buf[0]); i :='),
                   'undetermined', declarations=decl)

    def test_clock_and_random_contracts_require_the_resolved_sdk_call(self):
        self.reviewed_sdk()
        decl = ('import "core:time"\nimport "core:math/rand"\nimport "base:runtime"\n'
                'now :: proc() -> time.Time { p := make([]int,1); delete(p); _ = p[0]; return time.now() }')
        for body in ('_ = now()', '_ = rand.int63_max(4, runtime.default_random_generator())'):
            with self.subTest(body=body):
                self.check('for i in 0..<30 { '+body+' }', 'undetermined', declarations=decl)

    def test_byte_stream_owner_resize_width_and_file_lifetime(self):
        self.reviewed_sdk()
        decl = """import "core:os"
import "core:encoding/endian"
read :: proc(f: ^os.File) -> (bytes: [dynamic]byte, err: os.Error) {
    buf: [32]byte
    n, status := os.read(f,buf[:])
    if status != nil { return bytes,status }
    _, failure := append(&bytes,..buf[:n])
    return bytes,failure
}
"""
        open_file = 'f, err := os.open(os.args[0]); if err != nil { return }; defer os.close(f); '
        read = 'bytes, status := read(f); defer delete(bytes); if status != nil { return }; '
        grow = 'if resize(&bytes,16) != nil { return }; '
        use = 'word: u32 = 42; view := bytes[2:]; endian.unchecked_put_u32le(view[:4],word)'
        sdk = Path(subprocess.check_output(['odin','root'],text=True).strip())
        reviewed_endian = directory_matches(sdk/'core/encoding/endian',
            'eb214844ee9f0378a4a980fffe72a28b83fbfe20b5ec0d106d41b6e374dc2e2b')
        self.check(open_file+read+grow+use, 'safe' if reviewed_endian else 'undetermined', declarations=decl)
        if reviewed_endian:
            # The resize has its own relocation contract inside the condition.
            # It is only discharged after the entry proof establishes that
            # no retained byte view straddles the resize.
            for selection, expected in [('lifetime', True), ('lifetime,leak', False)]:
                run = self.invoke('rust','vet',['--vet='+selection,'--unverified','-json-errors'])
                self.assertEqual(run.returncode,0,run.stderr)
                packet = json.loads(run.stderr)
                resize = self.source.read_bytes().index(b'resize(&bytes')
                findings = [e for e in packet['errors'] if e.get('code') == 'thor/lifetime-unknown']
                self.assertEqual(any(e['pos']['offset']==resize for e in findings),expected)
        self.check(open_file+read+grow+use, 'undetermined', declarations=decl, flags=['-no-bounds-check'])
        for body in (
                open_file+read+grow+use.replace('[:4]', '[:3]'),
                open_file+read+use+'; '+grow,
                open_file+read+grow.replace('return', '_ = 0')+use,
                open_file.replace('if err != nil { return }', '_ = err')+read+grow+use,
                open_file.replace('if err != nil { return }', 'if err != nil { _, _ = read(f); return }')+read,
                open_file+'os.close(f); '+read,
                open_file+'defer os.close(f); '+read,
                open_file+read+'delete(bytes); '+use,
                open_file+read+grow+'alias := bytes; _ = alias',
        ):
            with self.subTest(body=body):
                self.check(body, 'undetermined', declarations=decl)
        # A borrowed file parameter can be read but cannot be closed by the helper.
        self.check(open_file+read, 'undetermined', declarations=decl.replace('buf: [32]byte', 'defer os.close(f); buf: [32]byte'))

    def test_retained_window_title_requires_live_terminated_storage(self):
        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = 'import rl "vendor:raylib"\nimport "core:fmt"'
        start = 'using rl; InitWindow(200,200,"test"); if !rl.IsWindowReady() {return}; '
        store = 'buf: [32]byte; '
        title = ('tag := IsKeyPressed(.R) ? "R" : "other"; '
                 's := fmt.bprintf(buf[:len(buf)-1],"mode %s %d",tag,3); '
                 'buf[len(s)] = 0; SetWindowTitle(cstring(&buf[0])); ')
        def loop(body):
            return 'for !WindowShouldClose() { '+body+' }; rl.CloseWindow()'
        self.check(start+store+loop(title), verdict, declarations=decl)
        # A second fixed buffer is ordinary I/O storage even when this program
        # also publishes a title. Its contents need no reserved terminator.
        read = 'input: [8]byte; n, err := os.read(os.stdin,input[:]); if err == nil { _ = n }; '
        self.check(start+store+read+loop(title), verdict, declarations=decl+'\nimport "core:os"')
        for body in (
                start+loop(store+title),
                start+store+loop(title.replace('[:len(buf)-1]', '[:]')),
                start+store+loop(title.replace('&buf[0]', '&buf[1]')),
                start+store+loop(title+'buf[len(buf)-1] = 65; '),
                start+store+loop(title+'return; '),
                start+loop('SetWindowTitle(rl.TextFormat("%d",3));'),
                start+loop('rl.BeginDrawing(); if IsKeyDown(.R) { continue }; rl.EndDrawing();'),
                start+'outer: for !WindowShouldClose() { rl.BeginDrawing(); for {break outer}; rl.EndDrawing() }; rl.CloseWindow()',
        ):
            with self.subTest(body=body):
                self.check(body,'undetermined',declarations=decl)

    def test_reusing_reserved_title_buffer_in_checked_and_unchecked_builds(self):
        # Read every replacement through the same retained pointer. A
        # shorter replacement must terminate at its own length.
        self.source.write_text('''package main
import "core:fmt"
main :: proc() {
    buf: [8]byte
    retained := cstring(&buf[0])
    messages := [3]string{"longer than seven", "short", ""}
    for message in messages {
        title := fmt.bprintf(buf[:len(buf)-1], "%s", message)
        buf[len(title)] = 0
        fmt.println(len(title), string(retained))
    }
}
''')
        for flags in ((), ('-disable-assert',), base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.splitlines(), ["7 longer ", "5 short", "0 "])

    def test_plain_board_operations_and_read_only_coordinate_tables(self):
        self.reviewed_sdk()
        decl = """import "core:math/rand"
Coord :: [2]int
moves :: []Coord{{0,0},{1,1}}
Board :: struct { cells: [2][2]int, choices: [dynamic; 2]Coord }
mark :: proc(b: ^Board, coords: []Coord, erase := false) -> (count:int) {
    clear(&b.choices)
    for p in coords { if erase {continue}; b.cells[p.y][p.x] = 1; append(&b.choices,p); count += 1 }
    return
}
"""
        body = ('b: Board; _ = mark(&b,moves); _ = mark(&b,moves,erase=true); '
                'selected := rand.choice(b.choices[:]); _ = b.cells[selected.y][selected.x]')
        self.check(body, 'safe', declarations=decl)
        self.check(body,'undetermined',declarations=decl.replace('count += 1','count += 1; exported = &b.cells[0][0]')+
                   '\nexported: ^int')
        # A slice field can carry stale storage. The fixed-capacity contract
        # requires every element in the aggregate to be reference-free.
        self.check(body, 'undetermined', declarations=decl.replace('cells: [2][2]int,', 'cells: [2][2]int, other: []int,'))

    def test_value_expansion_across_bindings_and_returns(self):
        declarations = """Pair :: [2]i8
Rows :> [3]Pair{{1,2},{3,4},{5,6}}
component_values :: expand_values
choose :: proc(index: int) -> (i8, i8) { return **Rows[index] }
"""
        for expression in ('**Rows[i]', '(**Rows[i])', 'expand_values(Rows[i])',
                           'component_values(Rows[i])', 'choose(i)'):
            for binding in ('a,b := EXPR', 'a,b :> EXPR', 'a,b := i8(0),i8(0); a,b = EXPR'):
                with self.subTest(expression=expression, binding=binding):
                    body = 'i:=2; ' + binding.replace('EXPR', expression) + '; _=a+b'
                    self.check(body, 'safe', declarations=declarations)
        self.check('parts :: expand_values; a,_:=parts(Rows[0]); _=a', 'safe', declarations=declarations)
        # Checked indexing can trap before a read. Safety does not imply that
        # indexing succeeds or that the numeric value was enumerated.
        self.check('i:=99; a,b:=**Rows[i]; _=a+b', 'safe', declarations=declarations)


    def test_expansion_depends_on_storage_and_effects(self):
        for typ, instance, names in [
                ('[1]i8', '{7}', 'x'), ('[3]u16', '{1,2,3}', 'x,_,z'),
                ('struct{a:i8, b:[2]int}', '{3,{4,5}}', 'x,y'),
                ('struct($T:typeid){a:T,b:T}', '(int){4,6}', 'x,y')]:
            with self.subTest(typ=typ):
                self.check(f'row:=R{instance}; {names}:=**row; _=x', 'safe', declarations=f'R::{typ}')
        self.check('x,_:=**rows[0];_=x', 'undetermined',
                   declarations='R::struct{x:int,part:[]int}\nrows :> [1]R{{1,nil}}')
        impure = 'idx::proc()->int{ b:=make([]int,1); delete(b); return b[0] }'
        self.check('pair:= [2][2]int{{1,2},{3,4}}; x,y:=**pair[idx()]; _=x+y', 'undetermined',
                   declarations=impure)
        # A same-named user procedure still needs an effect proof.
        self.check('row:=[2]int{1,2};x,y:=expand_values(row);_=x+y', 'undetermined',
                   declarations=impure+'\nexpand_values::proc(row:[2]int)->(int,int){return idx(),row[1]}')
        report = self.check('b:=make([]int,1); delete(b); _=b[0]; row:=[2]int{3,4}; x,y:=**row;_=x+y', 'unsafe')
        self.assertIn('release', report['trace'][-1]['message'].lower())
        report = self.check('row:=[2]int{3,4};x,y:=**row;_=x+y', 'undetermined', flags=['-no-bounds-check'])
        self.assertTrue(any('-no-bounds-check' in reason['message'] for reason in report['undetermined']))

    def test_unpacked_alias_reports_only_the_released_field(self):
        for container, obj in [('struct{left,right:[]int}', 'R{left=a,right=b}'),
                               ('[2][]int', 'R{a,b}')]:
            for expr in ('**obj', 'expand_values(obj)', 'extract(obj)'):
                for released, survivor, stale in [('a', 'b', 'first'), ('b', 'a', 'second')]:
                    for read in ('first', 'second'):
                        with self.subTest(container=container, expr=expr, released=released, read=read):
                            self.source.write_text(f"""package main
R::{container}
extract::expand_values
main::proc(){{
    a:=make([]int,1); b:=make([]int,1)
    obj:={obj}
    first,second:={expr}
    delete({released})
    _={read}[0]
    delete({survivor})
}}
""")
                            run = self.invoke('rust', 'vet', ['--vet=lifetime,leak', '--unverified', '-json-errors'])
                            self.assertEqual(run.returncode, 0, run.stderr)
                            packet = json.loads(run.stderr)
                            self.assertEqual(packet['memory_safety']['verdict'], 'undetermined')
                            issues = [e for e in packet['errors']
                                      if any('Definite lifetime: use of storage after' in m for m in e['msgs'])]
                            self.assertEqual([e['pos']['line'] for e in issues], [9] if read == stale else [])

    def test_coordinate_order_and_operand_evaluated_once_in_native_builds(self):
        self.source.write_text("""package main
import "core:fmt"
Pair :: [2]i8
Rows :> [16]Pair{{3,3},{0,0},{1,0},{2,0},{3,0},{0,1},{1,1},{2,1},
                 {3,1},{0,2},{1,2},{2,2},{3,2},{0,3},{1,3},{2,3}}
visits := 0
pick :: proc(i:int)->int { visits += 1; return i }
main :: proc() {
    for i in 0..<len(Rows) {
        x,y := **Rows[pick(i)]
        slot := (i+15)%16
        if int(x)!=slot%4 || int(y)!=slot/4 { panic("coordinate order") }
    }
    fmt.println(visits)
}
""")
        for flags in ((), ('-disable-assert',), base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), '16')

    def test_formatted_label_uses_constant_values_for_extent_and_terminator(self):
        verdict = 'safe' if self.reviewed_raylib() else 'undetermined'
        decl = 'import "core:fmt"\nimport rl "vendor:raylib"\nHalf::2\nN::Half*2\n'
        for end, expected in [('N-1', verdict), ('(Half+1)', verdict), ('len(buf)-Half', verdict),
                              ('N', 'undetermined'), ('len(buf)-(Half-Half)', 'undetermined')]:
            with self.subTest(end=end):
                self.check('rl.InitWindow(100,100,"test"); if !rl.IsWindowReady() {return}; '
                           f'buf:[N]byte; fmt.bprint(buf[:{end}],i8(-128)); '
                           '_=rl.MeasureText(cstring(&buf[0]),12); rl.CloseWindow()', expected, declarations=decl)

    def test_raylib_rotating_text_has_static_ownership(self):
        if not self.reviewed_raylib():
            self.skipTest('Fixture uses the reviewed Raylib binding')
        self.source.write_text('package main\nimport rl "vendor:raylib"\nmain :: proc() {\n'
                               's := rl.TextFormat("%d", 42); delete(s)\n}\n')
        run = self.invoke('rust', 'vet', ['--unverified','-json-errors'])
        self.assertEqual(run.returncode, 0, run.stderr)
        packet = json.loads(run.stderr)
        messages = [text for e in packet['errors'] if e.get('certainty') == 'definite' for text in e['msgs']]
        self.assertTrue(any('free borrowed stack or static storage' in text for text in messages), packet['errors'])

    def test_numeric_raylib_format_permission_checks_stay_local(self):
        if not self.reviewed_raylib():
            self.skipTest('Fixture uses the reviewed Raylib binding')
        header = 'package main\nimport rl "vendor:raylib"\n'
        self.source.write_text(header + 'main :: proc() { text :> rl.TextFormat("%d", 42); _ = text }')
        profile = self.root/'check-profile.json'
        env = {**os.environ, 'THOR_PROFILE': str(profile)}
        run = self.invoke('rust', 'check', env=env)
        self.assertEqual(run.returncode, 0, run.stderr)
        counters = json.loads(profile.read_text())['counters']
        self.assertEqual(counters.get('permissions.view_bodies', 0), 0)

        # Changing the wrapper body must invalidate the static-result contract.
        sdk = Path(subprocess.check_output(['odin', 'root'], text=True).strip())
        original = sdk/'vendor/raylib/raylib.odin'
        replacement = self.root/'raylib.odin'
        source = original.read_text()
        start = source.index('TextFormat :: proc')
        end = source.index('\n}', start)
        replacement.write_text(source[:start] +
            'TextFormat :: proc(text: cstring, args: ..any) -> cstring {\n'
            '    return fmt.caprintf(string(text), ..args)' + source[end:])
        overlay = self.root/'overlay.json'
        overlay.write_text(json.dumps({'Replace': {str(original): str(replacement)}}))
        self.source.write_text(header + 'main :: proc() { s := rl.TextFormat("%d", 42); delete(s) }')
        run = self.invoke('rust', 'vet', ['--overlay', str(overlay), '--unverified', '-json-errors'])
        self.assertEqual(run.returncode, 0, run.stderr)
        packet = json.loads(run.stderr)
        self.assertEqual(packet['memory_safety']['verdict'], 'undetermined')
        self.assertTrue(any(e.get('reason') == 'reference-provenance' for e in packet['errors']))
        self.assertFalse(any(e.get('certainty') == 'definite' for e in packet['errors']))

        # A numeric result does not excuse side effects while computing it.
        self.source.write_text(header + 'change :: proc(xs: []int) -> int {xs[0]=1;return xs[0]}\n'
                               'main :: proc() { xs :> []int{0}; _ = rl.TextFormat("%d",change(xs)) }')
        run = self.invoke('rust', 'check')
        self.assertNotEqual(run.returncode, 0)
        self.assertIn('read-only slice', run.stderr)

    def test_raylib_reaction_label_rounds_without_a_window(self):
        if not self.reviewed_raylib():
            self.skipTest('Native test needs the reviewed Raylib archives')
        self.source.write_text('package main\nimport rl "vendor:raylib"\nimport "core:fmt"\nimport "core:time"\n'
                               'main :: proc() {\n'
                               'elapsed := time.duration_milliseconds(125*time.Millisecond + 750*time.Microsecond)\n'
                               'message := rl.TextFormat("Your time: %.0f ms", elapsed)\n'
                               'fmt.println(string(message))\n}\n')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), 'Your time: 126 ms')

    def test_local_dependency_initialization_is_checked(self):
        dep = {'library/library.thor': 'package library\nnoop :: proc() {}'}
        self.check('library.noop()', 'safe', declarations='import "library"', files=dep)
        dep['library/library.thor'] += '\n@(init) install :: proc "contextless" () {}'
        r = self.check('library.noop()', 'undetermined', declarations='import "library"', files=dep)
        self.assertTrue(any(ends_at(e, 'library.thor') for e in r['undetermined']))

    def test_procedure_attribute_suppression_does_not_certify(self):
        r = self.check('helper()', 'undetermined', declarations=
                       '@(vet_ignore={.lifetime_unknown}) helper :: proc() { v := new(^int); _ = v }')
        self.assertTrue(any('new' in e['message'] for e in r['undetermined']))

    def test_branch_budget_and_recursion_give_reasons(self):
        self.check('for i in 0..<9 { v := make([]int, 1); delete(v) }', 'safe')
        self.check('for i in 0..<9 { v := make([]int, 1); if len(v)>0 { delete(v) } }', 'safe')
        # The failure count survives the iteration, so outcomes cannot merge.
        report = self.check('missed:=0; for i in 0..<9 { v:=make([]int,1); if len(v)>0 { delete(v) } else { missed=missed+1 } }; _=missed', 'undetermined')
        self.assertTrue(any('budget' in e['message'] for e in report['undetermined']))
        report = self.check('f(2)', 'undetermined', declarations='f :: proc(i: int) { if i > 0 { f(i-1) } }')
        self.assertTrue(any('Recursive' in e['message'] for e in report['undetermined']))

    def test_unsupported_configuration_attributes(self):
        r = self.check('', 'undetermined', flags=['-no-entry-point'])
        self.assertTrue(any('entry point' in e['message'] for e in r['undetermined']))
        self.check('v : int; _ = v', 'safe')
        r = self.check('v : rawptr; _ = v', 'undetermined')
        self.assertTrue(any(e['pos']['line'] == 4 for e in r['undetermined']))

    def test_invalid_source_returns_compiler_error(self):
        self.source.write_text('package main\nmain :: proc() { missing() }')
        result = self.invoke('rust', 'vet', ['-json-errors'])
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertNotIn('memory_safety', json.loads(result.stderr))

    def test_safe_default_and_removed_flag(self):
        self.source.write_text('package main\nmain :: proc() {}')
        ordinary = self.invoke('rust', 'vet', [])
        self.assertEqual(ordinary.returncode, 0, ordinary.stderr)
        self.assertEqual(len(ordinary.stderr.splitlines()), 1, ordinary.stderr)
        self.assertIn('Memory safety: safe', ordinary.stderr)
        packet = self.invoke('rust', 'vet', ['-json-errors'])
        self.assertEqual(json.loads(packet.stderr)['memory_safety']['leaks'], {'definite': 0, 'unverified': 0})
        removed = self.invoke('rust', 'vet', ['--memory-safety'])
        self.assertNotEqual(removed.returncode, 0, removed.stderr)
        self.assertIn('memory-safety', removed.stderr)
        self.assertNotIn('Memory safety:', removed.stderr)

    def test_unsafe_trace_always_exits_three(self):
        self.source.write_text('package main\nconsume :: proc(xs: []int) { _ = xs[0] }\n'
                               'main :: proc() { v := make([]int, 2); alias := v[:]; delete(v); consume(alias) }')
        for args in ([], ['--unverified'], ['--unverified=summary'], ['-ignore-warnings']):
            with self.subTest(args=args):
                text = self.invoke('rust', 'vet', args)
                self.assertEqual(text.returncode, 3, text.stderr)
                self.assertIn('Memory safety: unsafe', text.stderr)
                self.assertIn('Trace:', text.stderr)
                self.assertIn('after its release', text.stderr)
                result = self.invoke('rust', 'vet', [*args, '-json-errors'])
                self.assertEqual(result.returncode, 3, result.stderr)
                trace = json.loads(result.stderr)['memory_safety']['trace']
                self.assertIn("Call 'consume'", trace[-2]['message'])
                self.assertEqual(trace[-1]['pos']['line'], 2)

    def test_undetermined_reasons_require_unverified_in_text_and_json(self):
        self.source.write_text('package main\nmain :: proc() {}')
        for modes, show in (([], False), (['--unverified'], True), (['--unverified=error'], True),
                            (['--unverified', '--unverified=summary'], False)):
            with self.subTest(modes=modes):
                args = ['-no-entry-point', *modes]
                text = self.invoke('rust', 'vet', args)
                self.assertEqual(text.returncode, 0, text.stderr)
                self.assertIn('Memory safety: undetermined', text.stderr)
                self.assertEqual('Undetermined:' in text.stderr, show)
                self.assertEqual('no closed executable entry point' in text.stderr, show)
                self.assertEqual('Use --unverified' in text.stderr, not show)
                result = self.invoke('rust', 'vet', [*args, '-json-errors'])
                self.assertEqual(result.returncode, 0, result.stderr)
                report = json.loads(result.stderr)['memory_safety']
                self.assertEqual(report['undetermined_count'], 1)
                self.assertEqual(len(report['undetermined']), int(show))

    def test_project_verdict_only_for_readonly_vet_with_both_memory_checks(self):
        self.source.write_text('package main\nmain :: proc() {}')
        for command, flags, expected in (
                ('vet', ['--vet=lifetime,leak'], True), ('vet', ['--vet=immutable'], False),
                ('vet', ['--vet=lifetime'], False), ('vet', ['--vet=leak'], False),
                ('vet', ['--apply'], False), ('vet', ['--ask'], False), ('check', ['--vet'], False)):
            with self.subTest(command=command, flags=flags):
                result = self.invoke('rust', command, [*flags, '-json-errors'])
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual('memory_safety' in json.loads(result.stderr or '{}'), expected)

    def test_native_test_harness_gets_its_own_scope_reason(self):
        r = self.check('', 'undetermined', declarations='import "core:testing"\n@(test) sample :: proc(t: ^testing.T) {}',
                       flags=['-build-mode:test'])
        self.assertTrue(any('native test runner' in e['message'] for e in r['undetermined']))

    def test_promoted_leak_warning_keeps_separate_safe_verdict(self):
        self.source.write_text('package main\nmain :: proc() { v := make([]int,2); _ = v }')
        r = self.invoke('rust', 'vet', ['--unverified=error', '-json-errors'])
        self.assertEqual(r.returncode, 1, r.stderr)
        packet = json.loads(r.stderr)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe')
        self.assertEqual(packet['memory_safety']['leaks']['unverified'], 1)
        self.assertTrue(any(e.get('code')=='thor/leak-unknown' and e['type']=='error' for e in packet['errors']))

    def test_plain_vet_keeps_lint_suppression_without_hiding_the_verdict(self):
        for attribute, suppressed in (('@(vet_ignore={.leak_unknown})', True), ('', False),
                                      ('@(vet_ignore={.leak_unknown})', True)):
            self.source.write_text('package main\nhelper :: proc() { ' + attribute +
                                   ' v := make([]int,2); _ = v }\nmain :: proc() {}')
            result = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
            self.assertEqual(result.returncode, 0, result.stderr)
            packet = json.loads(result.stderr)
            self.assertEqual(packet['memory_safety']['verdict'], 'safe')
            self.assertEqual(packet['memory_safety']['leaks']['unverified'], 0 if suppressed else 1)
            self.assertEqual(any(e.get('code') == 'thor/leak-unknown' for e in packet['errors']), not suppressed)

    def test_native_runtime_behavior_in_supported_build_configurations(self):
        self.source.write_text('package main\nmain :: proc() { v ~:= make([]int,2); v[1]=7; if v[1]!=7 { panic("wrong value") } }')
        for flags in [[], ['-disable-assert'], base.UNCHECKED]:
            with self.subTest(flags=flags):
                result = self.invoke('rust', 'run', flags)
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_repeated_runs_deduplicate_reasons_and_preserve_verdict(self):
        first = self.check('v ~:= make([]int, 3); _ = v[0]', 'safe')
        second = self.check('v ~:= make([]int, 3); _ = v[0]', 'safe')
        self.assertEqual(first, second)
