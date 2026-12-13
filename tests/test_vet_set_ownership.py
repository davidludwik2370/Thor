"""Set access, table ownership, and shallow string keys. Negative cases are vetted only."""
import unittest

from tests import test_vet_more_contracts as contracts


def program(body):
    imports = 'import sets "thor:sets"\n' if 'sets.' in body else ''
    return 'package main\n' + imports + 'main :: proc() {\n' + body.replace(';', '\n') + '\n}\n'


class SetOwnership(unittest.TestCase):
    setUpClass = classmethod(contracts.EntryContracts.setUpClass.__func__)
    setUp = contracts.EntryContracts.setUp
    invoke = contracts.EntryContracts.invoke
    reviewed_sdk = contracts.EntryContracts.reviewed_sdk
    packet = contracts.EntryContracts.packet
    rejected = contracts.EntryContracts.rejected

    def clean(self, body):
        packet = self.packet(program(body))
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        self.assertFalse([e for e in packet['errors']
                          if e['code'].startswith(('thor/lifetime', 'thor/leak', 'thor/cleanup'))], packet)

    def test_shallow_reads_and_one_cleanup(self):
        self.reviewed_sdk()
        for cleanup in ('delete(a)', 'delete(b)', 'defer delete(b)', 'sets.destroy(b)'):
            with self.subTest(cleanup=cleanup):
                self.clean('a:=set[string]{"a","a"}; b:=a; c:=b; assert("a" in c); ' + cleanup)
        self.clean('a:set[int]=set[int]{1}; b:set[int]=(a); assert(1 in b);delete(a)')
        self.clean('a ~:= set[int]{1}; b:=a; assert(1 in b); a+=2; assert(2 in a)')
        self.clean('a:set[string]; defer delete(a); a+="one"; a+="two"; b:=a; '
                   'for key in b {assert(key in a)}; clear(a); assert(len(a)==0)')

    def test_fresh_results_and_consumed_temporaries(self):
        self.reviewed_sdk()
        for op in ('|', '&', '~', '-'):
            with self.subTest(op=op):
                self.clean('a:=set[int]{1,2}; b:=a; c:=b ' + op + ' set[int]{2,3}; '
                           'delete(a); c+=8; assert(8 in c); delete(c)')
        self.clean('a:=set[int]{1}|set[int]{2}; defer delete(a); a|=set[int]{4}; '
                   'assert(1 in a); assert(len(set[int]{2})==1); assert(3 in set[int]{3})')
        self.clean('a:=set[string]{"One"}; b:=sets.clone(a); sets.destroy(a); '
                   'b+="Two"; assert("Two" in b); sets.destroy(b)')

    def test_separate_cleanup_obligations(self):
        self.reviewed_sdk()
        for body in ('a:=set[int]{1}; defer delete(a); b:=a|set[int]{3}; assert(1 in b)',
                     'a:=set[int]{1}; defer delete(a); assert(1 in sets.clone(a))',
                     'a:=set[int]{1}; b:=sets.clone(a); delete(b)',
                     'x:=f"key {4}"; a:=set[string]{x}; delete(a)'):
            with self.subTest(body=body):
                packet = self.packet(program(body))
                self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
                leaks = [e for e in packet['errors'] if e['code'].startswith('thor/leak')]
                self.assertEqual(len(leaks), 1, packet)

    def test_clone_requires_a_resolved_library_contract(self):
        self.reviewed_sdk()
        body = 'main :: proc(){ a:=set[int]{1}; b:=bag.clone(a); delete(a); _=1 in b; delete(b) }'
        packet = self.packet('package main\nimport bag "thor:sets"\n' + body)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        self.rejected('package main\nclone :: proc(src:set[int])->set[int] {return src}\n'
                      + body.replace('bag.clone', 'clone'))

    def test_released_tables_have_a_concrete_trace(self):
        self.reviewed_sdk()
        for initial, query in (('set[int]{1}', '1 in b'), ('set[string]{"hi"}', '"hi" not_in b')):
            for tail in ('delete(a); _ = ' + query, 'delete(b); delete(a)',
                         'defer delete(a); delete(b)', 'defer delete(b); defer delete(a)'):
                with self.subTest(initial=initial, tail=tail):
                    packet = self.packet(program('a:=' + initial + ';alias:=a;b:=alias;' + tail))
                    safety = packet['memory_safety']
                    self.assertEqual(safety['verdict'], 'unsafe', packet)
                    trace = safety['trace']
                    self.assertIn('set table', trace[-1]['message'].lower())
                    self.assertTrue(any('Release set table' in e['message'] for e in trace[:-1]), trace)
                    self.assertTrue(any("Bind 'b'" in e['message'] for e in trace), trace)

    def test_mutation_and_alias_boundaries(self):
        for tail in ('a+=1; assert(1 in b)', 'b+=1; assert(1 in a)', 'a+=2; delete(b)',
                     'defer delete(b); a+=2', 'for k in b { a-=k }',
                     'for k in b { clear(a) }', 'a+=2; c:=sets.clone(b); delete(c)'):
            with self.subTest(tail=tail):
                self.rejected(program('a:=set[int]{3}; b:=a; ' + tail))

    def test_nonretained_literals_leave_room_for_real_owners(self):
        # More probes than object slots, still within the step budget. The
        # stored key and table must retain their identities all the way through.
        probes = ''.join(f'_="probe {i}" in s;_="row 2"==k;' for i in range(270))
        body = 'k:=f"row {2}"; s:=set[string]{k};' + probes
        for end, expected in (('delete(s);delete(k)', False),
                              ('delete(k);_="row 2" in s;delete(s)', True)):
            with self.subTest(end=end):
                packet = self.packet(program(body + end))
                errors = packet['errors']
                self.assertFalse(any(e['code']=='thor/cleanup-incomplete' for e in errors), errors)
                self.assertEqual(any(e['code'].startswith('thor/lifetime') for e in errors), expected, errors)

    def test_borrowed_string_bytes(self):
        self.reviewed_sdk()
        self.clean('k ~:= f"row {2}"; a ~:= set[string]{k}; b:=a; assert(k in b)')
        self.clean('k:=f"row {2}"; defer delete(k); a:=set[string]{k}; defer delete(a); '
                   'b:=sets.clone(a); defer delete(b); assert(k in b)')
        for init in ('a:=set[string]{k}', 'a:set[string]; a+=k'):
            for retire in ('delete(a)', 'clear(a)', 'a-=k'):
                with self.subTest(init=init, retire=retire):
                    tail = '' if retire=='delete(a)' else ';assert("row 2" not_in a);delete(a)'
                    self.clean('k:=f"row {2}";' + init + ';' + retire + ';delete(k)' + tail)
        self.clean('k:=f"row {2}"; a:=set[string]{k}; b:=sets.clone(a); delete(a); '
                   'assert("row 2" in b); delete(b); delete(k)')

    def test_borrow_survives_original_table(self):
        for copy in ('sets.clone(a)', 'a | set[string]{"other"}', 'set[string]{"other"} ~ a',
                     'a & set[string]{"row 2"}', 'a - set[string]{"other"}'):
            with self.subTest(copy=copy):
                packet = self.packet(program('k:=f"row {2}"; a:=set[string]{k}; b:=' + copy +
                                             ';delete(a);delete(k); _ = "row 2" in b;delete(b)'))
                safety = packet['memory_safety']
                self.assertEqual(safety['verdict'], 'undetermined', packet)
                self.assertTrue(any('borrow' in e['message'] for e in safety['undetermined']), packet)
                self.assertIn('thor/lifetime-unknown', [e['code'] for e in packet['errors']], packet)

    def test_unresolved_storage_stays_unverified(self):
        for body in ('k:=f"row {2}"; a:=set[string]{k}; defer delete(a); delete(k); assert("row 2" in a)',
                     'k:=f"row {2}"; a:=set[string]{k}; b:=k[:]; clear(a); delete(k); assert(b=="row 2")',
                     'a:set[string]; defer delete(a); {k:=f"row {2}";defer delete(k);a+=k}; assert("row 2" in a)',
                     'k:=f"row {2}"; a:=set[string]{k}; b:=sets.clone(a); clear(a); delete(k); assert("row 2" in b)',
                     'k:=f"row {2}"; a:=set[string]{k}; a-="other";delete(k);assert("row 2" in a)',
                     'k:=f"row {2}"; j:=f"row {3}"; a:=set[string]{k,j}; a-=j; delete(k); _="row 2" in a',
                     'k:=f"row {2}"; a:=set[string]{k}; defer delete(a); delete(k); defer delete(k)',
                     'k:=f"row {2}"; a:=set[string]{k}; clear(a);delete(k);a+=k',
                     'a:=set[string]{"hi"}; defer delete(a); for k in a { delete(k) }'):
            with self.subTest(body=body):
                self.rejected(program(body))
