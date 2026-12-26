"""Core 8.5. Nested transfers, continuation points and return snapshots."""
import itertools
import unittest

from tests import test_rust_compiler as base, test_translation_places as places
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel


def predict(count, mode, depth, take):
    """Flat event oracle. Never inspect either interpreter or the generated table."""
    log = []
    ordinary = '.normal'
    for i in range(depth):
        log.append(1)  # guard
        if i == count:
            break
        log.append(5)
        if not take:
            log.extend([0, 4])
        elif mode in (6, 7, 8):
            if mode == 8:
                log.append(4)  # return operand before a failing cleanup
            log.append(2)
            return ('.diverged' if mode == 7 else '(.abort 1)'), log
        elif mode in (3, 4, 9):
            if mode == 3:
                log.append(4)
                end = '(.send (p 31) [num 5,num 6])'
            elif mode == 4:
                log.append(2)
                end = '(.send (p 60) [num 2,num 5])'
            else:
                end = '(.send (p 30) [num 2,num 3])'
            return end, log + [6, 3, 8, 9]
        elif mode in (2, 5):
            return ordinary, log + [6, 3, 8, 10, 9]
        elif mode == 1:
            log.append(6)
        else:
            log.extend([2, 6, 4])
        log.extend([3, 7])  # per-iteration defer, then post
    else:
        return '(.pending (p 20))', log
    return ordinary, log + [8, 10, 9]


def cases():
    yield 'open RegionTests PlaceTests'
    yield 'set_option maxRecDepth 40000'
    yield 'set_option maxHeartbeats 30000000'
    for c, m, n, b in itertools.product(range(4), range(10), range(5), (False, True)):
        end, events = predict(c, m, n, b)
        yield (f'example : matchesTrace {c} {m} {n} {str(b).lower()} {end} {events} '
               ':= by decide +kernel')


class Kernel(unittest.TestCase):
    def test_cumulative_regions(self):
        main = base.ROOT/'tests/translation_regions.lean'
        with kernel(tuple(modules('ThorRegionLocal'))) as (lean, script):
            lean('-R', 'tests', '-o', str(script.with_name('translation_places.olean')),
                 'tests/translation_places.lean')
            script.write_text('\n'.join([main.read_text(encoding='utf8'), *cases()])+'\n',
                              encoding='utf8')
            lean(str(script))


SNAPSHOT = '''package main
import "core:fmt"
trace: int
mark :: proc(n:int) { trace = trace*10+n }
gate :: proc(ok:bool)->(int,bool){ return 7,ok }
r :: proc(k:int) -> (x:int, ok:bool) {
    x=2; ok=true
    defer {mark(x); mark(int(ok)); x=8; ok=false}
    if k==1 do return 5,false
    if k==2 { v:= gate(false) or_return; x=v }
    return
}
main::proc(){
    for i in 0..<3 {
       trace=0
       v,ok:=r(i)
       fmt.println(i, v, ok,trace)
    }
}
'''
SNAPSHOT_OUT = '''0 2 true 21
1 5 false 50
2 2 false 20'''


MIDDLE = '''package main
import "core:fmt"
trace:int
mark::proc(x:int)->int {trace=trace*10+x;return x}
main::proc(){
 for i in 0..=3 {
    trace=0
    switch mark(i) {
    case mark(1),mark(2): defer _=mark(6); _=mark(4);fallthrough
    case: _=mark(7)
    case mark(3): _=mark(8)
    }
    fmt.println(i,trace)
 }
}
'''
MIDDLE_OUT = '''0 1237
1 11467
2 212467
3 31238'''


LABELS = '''package main
import "core:fmt"
log:i64
mark::proc(n:int) {log=log*10+i64(n)}
gate::proc(i:int)->(int,bool) {mark(6);return i+1,i<1}
advance::proc(i:int)->int{mark(7);return i+1}
walk::proc(route:int)->(n:int,ok:bool){
    n=1
    defer mark(9)
    outer: for i:=0; i<2; i=advance(i) {
        defer mark(8)
        mark(1)
        inner: for j in 0..<1 {
            defer mark(5)
            switch route {
                case 0: defer mark(2); continue outer
                case 1: defer mark(2); break outer
                case 2: defer mark(2); fallthrough
                case 3: defer mark(3); break inner
                case 4: defer mark(2); continue inner
                case 5: defer mark(2); return 99,false
                case: defer mark(2); n=gate(i) or_return
            }
            mark(4)
        }
        mark(3)
    }
    return n,true
}
main::proc(){
    for i in 0..<7 {
       log=0
       n,ok:=walk(i)
       fmt.println(n,ok,log)
    }
}
'''
LABELS_OUT = '''1 true 12587125879
1 true 12589
1 true 123538712353879
1 true 1353871353879
1 true 1253871253879
99 false 12589
1 false 16245387162589'''


SKIP = '''package main
import "core:fmt"
log: int
mark :: proc(k, x:int)->int {log=log*10+k;return x}
main::proc(){
    for i in 0..=2 {
        a:=[2]int{7,9}
        log=0
        a[mark(1,-1)], a[mark(2,1)] = switch mark(3,i) {
            case < mark(4,1): break
            case mark(5,1), mark(6,9): mark(7,42), mark(8,43)
            case: mark(7,10),mark(8,11)
        }
        fmt.println(i,a,log)
    }
}
'''
SKIP_OUT = '''0 [7, 9] 1234
1 [7, 43] 1234578
2 [7, 11] 12345678'''


LATE = '''package main
import "core:fmt"
gate::fn(pass:bool)->(int,bool){return 7,pass}
pick::fn(mode:int)->(out:[]int,n:int,ok:bool){
    a:=make([]int,1)
    b:=make([]int,2)
    a[0]=11
    b[0]=23
    out=a
    n=1
    ok=true
    defer {out=b; n=n*10+4}
    defer delete(a)
    if mode==0 {
        defer n=n*10+2
        return a,3,false
    }
    if mode==1 {
        defer n=n*10+5
        v:=gate(false) or_return
        n=v
    }
    return
}
measure::fn(i:int)->int{
    x,n,ok:=pick(i)
    answer:=x[0]*10000+n*10+int(ok)
    delete(x)
    return answer
}
fold::fn()->[3]int{return [3]int{measure(0),measure(1),measure(2)}}
FOLD::#run fold()
main::proc(){
    fmt.println(FOLD)
    for i in 0..<3 { fmt.println(measure(i)) }
}
'''
LATE_OUT = '''[233240, 231540, 230141]
233240
231540
230141'''


VISIT = '''package main
import "core:fmt"

walk :: proc(values: []int) -> int {
    visits := 0
    outer: for &v, (i: i8) in values {
        defer visits += 1
        v = 1000 + int(i)
        if i < 127 do continue outer
        break outer
    }
    return visits
}

main :: proc() {
    data: [129]int
    visits := walk(data[:])
    fmt.println(visits, data[0], data[127], data[128])
}
'''
VISIT_OUT = '''128 1000 1127 0'''


OPTIONS = '''package main
import "core:fmt"

trace: i64
mark :: proc(n: int) { trace = trace*10 + i64(n) }
next :: proc(i: int) -> int { mark(7); return i+1 }
get :: proc(x: int, pass: bool) -> (int, bool) { mark(x); return x, pass }

walk :: proc() {
    defer mark(9)
    when true {
        defer mark(8)
    } else {
        defer mark(0)
    }
    for i:=0; i<4; i=next(i) {
        defer mark(5)
        a := get(1, i>0) or_continue
        if i==1 { defer mark(3); mark(a+1) }
        b := get(4, i<2) or_break
        mark(b+2)
    }
    mark(2)
}
main :: proc() {
    walk()
    fmt.println(trace)
}
'''
OPTIONS_OUT = '1571234657145289'



# The finite, non-trapping subset of the Lean scenario. Its output is an
# event list followed by the named result and status on each line.
MATRIX = '''package main
import "core:fmt"
mark :: proc(n:int){fmt.printf("%d ", n)}
advance :: proc(i:int)->int{mark(7);return i+1}
gate :: proc(i,count:int)->bool{mark(1);return i<count}
early :: proc()->(int,bool){mark(2);return 12,false}
example :: proc(count,mode:int,take:bool)->(v:int,ok:bool){
    defer mark(9)
    v,ok=2,true
    scope: {
        defer mark(8)
        outer: for i:=0;gate(i,count);i=advance(i){
            defer mark(3)
            mark(5)
            if take {
                defer mark(6)
                switch mode {
                case 0: mark(2)
                case 1: continue outer
                case 2: break outer
                case 3: mark(4);return 5,false
                case 4: v=early() or_return
                case 5: break scope
                case 9: return
                }
            } else {mark(0)}
            mark(4)
        }
    }
    mark(10)
    return
}
main :: proc(){
    for c in 0..<4 {
        for m in ([7]int{0,1,2,3,4,5,9}) {
            for b in ([2]bool{false,true}) {
                v,ok:=example(c,m,b)
                fmt.println(v,int(ok))
            }
        }
    }
}
'''


def native_traces():
    lines = []
    for count, mode, take in itertools.product(range(4), (0, 1, 2, 3, 4, 5, 9), (False, True)):
        _, log = predict(count, mode, count+1, take)
        results = (2, 1)
        if take and count:
            if mode == 3:
                results = (5, 0)
            elif mode == 4:
                results = (2, 0)
        lines.append(' '.join(map(str, [*log, *results])))
    return '\n'.join(lines)


BAD_DOMAIN = '''package main
main :: proc() {
    a: [129]int
    for _, (i: i8) in a { _ = i }
}
'''
BAD_SKIP = '''package main
main :: proc() {
    x := switch true { case true: break; case: 1 }
    _ = x
}
'''


class Native(unittest.TestCase):
    setUpClass = classmethod(places.Native.setUpClass.__func__)
    setUp = places.Native.setUp
    invoke = places.Native.invoke
    profile = places.Native.profile
    delivered = places.Native.delivered
    programs = places.Native.programs

    def test_named_outputs_and_status(self):
        self.programs(SNAPSHOT, SNAPSHOT_OUT, odin=True)

    def test_default_in_middle_and_fallthrough(self):
        self.programs(MIDDLE, MIDDLE_OUT, odin=True)

    def test_nested_labels_post_and_early_exit(self):
        self.programs(LABELS, LABELS_OUT, odin=True)

    def test_conditional_assignment_to_aliases(self):
        self.programs(SKIP, SKIP_OUT)

    def test_owned_tuple_and_scalar_sibling_runtime_and_run(self):
        self.programs(LATE, LATE_OUT)

    def test_last_representable_index_and_reference_binding(self):
        self.programs(VISIT, VISIT_OUT)

    def test_conditional_registration_and_optional_transfers(self):
        self.programs(OPTIONS, OPTIONS_OUT, odin=True)

    def test_observation_oracle_against_native_programs(self):
        self.programs(MATRIX, native_traces(), odin=True)

    def test_invalid_skip_and_static_narrowing_locations(self):
        for src, site, message in [
            (BAD_DOMAIN, '4:16', 'indices do not fit'),
            (BAD_SKIP, '3:10', 'requires an ordinary = assignment'),
        ]:
            self.source.write_text(src, encoding='utf8')
            for flags in MODES:
                with self.subTest(site=site, flags=flags):
                    r = self.invoke('rust', 'build', flags=flags, directory=True)
                    self.assertEqual(r.returncode, 1, r.stderr)
                    self.assertIn(f'main.thor({site})', r.stderr)
                    self.assertIn(message, r.stderr)
                    self.assertIn(src.splitlines()[int(site.split(':')[0])-1].strip(), r.stderr)
