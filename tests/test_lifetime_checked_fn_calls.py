"""A completed value-only fn proof frees work for its caller's lifetime checks."""
import unittest

from tests import test_lifetime_cache as cache
from tests import test_rust_compiler as native


def workload(tail):
    # Keep the helper modest in isolation. Replaying it on each of the caller's
    # paths exhausted the per-root budget before reaching the trailing operation.
    return '''package main
Pair :: struct { key: int, data: [3]int }
score :: fn(input: [3]Pair, descending := true) -> Pair {
    result := input[0]
    for row in input {
        for item in row.data {
            if descending && item > result.key { result.key = item }
            else if !descending && item < result.key { result.key = item }
        }
    }
    return result
}
driver :: proc(input: [3]Pair) {
    row := input[0]
''' + '\n'.join('    row = score({row, input[1], input[2]}' + (', descending=false)' if i % 2 else ')')
                   for i in range(80)) + '''
    _ = row
    xs := make([]int, 1)
    // Keep the driver out of the immediate-defer scratch summary. This
    // regression specifically exercises the individual checked fn calls.
    _ = len(xs)
''' + tail + '''
}
main :: proc() { driver({}) }
'''


class CheckedFnCallLifetimeTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    vet = cache.LifetimeCacheTests.vet

    def test_caller_after_repeated_aggregate_calls(self):
        self.source.write_text(workload('    defer delete(xs)'))
        for flags in ([], ['-disable-assert']):
            packet, counts = self.vet('--unverified', *flags)
            self.assertGreaterEqual(counts.get('lifetime.checked_inline_calls', 0), 80, counts)
            self.assertEqual(packet['errors'], [], packet)
        self.source.write_text(workload('    delete(xs)\n    _ = xs[0]'))
        packet, counts = self.vet('--unverified')
        self.assertGreaterEqual(counts.get('lifetime.checked_inline_calls', 0), 80, counts)
        line = next(i for i, s in enumerate(self.source.read_text().splitlines(), 1) if '_ = xs[0]' in s)
        self.assertIn(('thor/lifetime', line), [(d['code'], d['pos']['line']) for d in packet['errors']], packet)
        self.assertFalse(any('budget reached' in d['msgs'][0] for d in packet['errors']), packet)
        _, unchecked = self.vet('--unverified', *native.UNCHECKED, command='build')
        self.assertNotIn('lifetime.checked_inline_calls', unchecked)

    def test_specialized_signature_and_owned_result_remain_distinct(self):
        self.source.write_text('''package main
Pair :: struct { x: int }
first :: fn(items: [2]$T) -> T { items[0] }
owned :: fn(n: int) -> []int { return make([]int, n) }
main :: proc() {
    _ = first([2]int{1, 2})
    _ = first([2]Pair{{1}, {2}})
    xs := owned(2)
    delete(xs)
    _ = xs[0]
}
''')
        packet, counts = self.vet('--unverified')
        self.assertGreaterEqual(counts.get('lifetime.checked_inline_calls', 0), 2, counts)
        # A returned owner may be empty in the lifetime model. Its cleanup and
        # origin must still reach the subsequent read under either checker mode.
        findings = packet['errors']
        self.assertEqual([(d['code'], d['pos']['line'], d['related'][0]['pos']['line']) for d in findings],
                         [('thor/lifetime-unknown', 10, 8)], packet)
        without, counts = self.vet('--unverified', '--fn-safety=off')
        self.assertNotIn('lifetime.checked_inline_calls', counts)
        self.assertEqual(findings, without['errors'], without)

    def test_call_arguments_and_nested_borrowed_inputs_are_still_checked(self):
        self.source.write_text('''package main
Box :: struct { values: []int }
score :: fn(value: int) -> int { value+1 }
read :: fn(box: Box) -> int { len(box.values) }
main :: proc() {
    xs := make([]int, 1)
    box := Box{xs}
    delete(xs)
    _ = score(xs[0])
    _ = read(box)
}
''')
        packet, _ = self.vet('--unverified')
        lines = {d['pos']['line'] for d in packet['errors'] if d['code'] == 'thor/lifetime'}
        self.assertEqual(lines, {9, 10}, packet)

    def test_cached_interface_rechecks_actual_integer_provenance(self):
        self.source.write_text('''package main
Box :: struct { numbers: [1]uintptr }
first :: fn(b: Box) -> uintptr { b.numbers[0] }
main :: proc() {
    _ = first(Box{{7}})
    p := new(int)
    copy := first(Box{{uintptr(p)}})
    free(p)
    _ = ((^int)(copy))^
}
''')
        checked, counts = self.vet('--unverified')
        self.assertEqual(counts.get('lifetime.checked_inline_calls'), 1, counts)
        replay, _ = self.vet('--unverified', '--fn-safety=off')
        self.assertEqual(checked['errors'], replay['errors'])
        self.assertTrue(any('provenance' in d['msgs'][0] and d['pos']['line'] == 7
                            for d in checked['errors']), checked)

    def test_scoped_owned_string_result_is_cleaned_in_caller(self):
        self.source.write_text('''package main
import "core:fmt"
format :: #force_inline fn(n: int) -> string { f"value={n}" }
main :: proc() {
    text ~:> format(7)
    fmt.println(text)
}
''')
        packet, _ = self.vet('--unverified')
        self.assertEqual(packet['errors'], [], packet)
        for flags in (['-debug'], native.UNCHECKED):
            outcome = self.invoke('rust', flags=[*flags, '--comptime=required', '--track-allocations=basic'])
            self.assertEqual((outcome.returncode, outcome.stdout.strip(), outcome.stderr), (0, 'value=7', ''))
