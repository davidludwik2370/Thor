"""Caller-visible behavior across generated helpers with distinct exit destinations."""
import json
import unittest

from tests import test_rust_compiler as native
from tests.test_branch_locations import PREFIX
from verification.practical import mixed_cases as gen

PROFILES = ([], ['-disable-assert'], native.UNCHECKED)
LABELS = PREFIX + '''Err :: enum { Good, Bad, Lost }
miss :: proc(s:^int, value:$T) -> (T,bool) #optional_ok {
    s^ = s^*10+1
    return value,false
}
error :: proc(s:^int) -> (int,Err) { s^=s^*10+1; return 99,.Lost }
mark :: proc(s:^int, d:int) { s^ = s^*10+d }
trial :: proc(s:^int, mode:int) -> (result:int, err:Err) {
    result = 77
    defer mark(s,9)
    outer: for i in 0..<2 {
        if i != 0 { mark(s,3); break }
        defer mark(s,8)
        inner: for j in 0..<2 {
            if j != 0 { mark(s,5); break }
            defer mark(s,6)
            result = switch mode {
                case 0: (miss(s,1) or_continue inner)
                case 1: (miss(s,2) or_continue /* outer loop */ outer)
                case 2: (miss(s,3) or_break inner)
                case 3: (miss(s,4) or_break outer)
                case 4: (error(s) or_return)
                case: 42
            }
            mark(s,2)
        }
        mark(s,4)
    }
    mark(s,7)
    return result,.Good
}
main :: proc() {
    for mode in 0..<6 {
        log := 0
        value, status := trial(&log,mode)
        fmt.println(log, value, status)
    }
}
'''

LOCATIONS = PREFIX + '''read :: proc(i, site:int) -> (int,bool) { return 1,i!=site }
trial :: proc() -> (value:int,ok:bool) {
    defer record("procedure",#branch_location)
    for i in [1,2,0,3] {
        defer record("loop",#branch_location)
        value += int((read(i,1) or_continue) in
            (switch i {
            case 2: /* 🌱 */ (read(i,2) or_continue)
            case: 0
            })..<(read(i,3) or_return)+1)
    }
    return value,true
}
main :: proc(){ value,ok:=trial(); fmt.println(value,ok) }
'''


class MixedExitTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    command_timeout = 150

    def run_source(self, src, flags):
        self.source.write_text(src, newline='')
        result = self.invoke('rust', flags=flags)
        self.assertEqual(result.returncode, 0, result.stderr[:1400])
        self.assertNotIn('leak', result.stderr.lower())
        return result.stdout.splitlines()

    def test_mixed_exit_matrix(self):
        expected = list(gen.observations())
        self.assertEqual(len(expected), 216)
        for nested in (False, True):
            for staged in (False, True):
                src = gen.source(staged, nested)
                for flags in PROFILES:
                    with self.subTest(nested=nested, staged=staged, flags=flags):
                        actual = self.run_source(src, flags)
                        self.assertEqual(len(actual), len(expected))
                        for i, (line, want) in enumerate(zip(actual, expected)):
                            self.assertEqual(tuple(map(int,line.split())), want, (i, gen.TRIPLES[i%27]))

    def test_labels_distinguish_inner_outer_and_return(self):
        # 5 and 3 mark the next inner and outer iterations respectively.
        # A break must skip the right one. Defers 6,8,9 run inside out.
        expected = ['16548379 77 Good', '168379 77 Good', '1648379 77 Good',
                    '16879 77 Good', '1689 77 Lost', '26548379 42 Good']
        for flags in PROFILES:
            with self.subTest(flags=flags):
                actual = self.run_source(LABELS, flags)
                self.assertEqual(actual, expected)

    def test_defer_identifies_first_failure_and_fallthrough(self):
        for newline in ('\n','\r\n'):
            src = LOCATIONS.replace('\n',newline)
            lines = src.splitlines()
            def location(site, scope='loop'):
                line, = [n for n, text in enumerate(lines,1) if site in text]
                col = lines[line-1].index(site)+1
                return f'{scope}|{self.source}|{line}|{col}|trial'
            expected = [location('read(i,1)'), location('read(i,2)'),
                        f'loop|{self.source}|{lines.index("    }")+1}|5|trial',
                        location('read(i,3)'),location('read(i,3)','procedure'),'1 false']
            for flags in PROFILES:
                with self.subTest(flags=flags, newline=newline):
                    actual = self.run_source(src,flags)
                    self.assertEqual(actual,expected)

    def test_bad_transfers_blame_the_original_site(self):
        for fixture, old, new, blame, message in [
            (LOCATIONS, 'read(i,2) or_continue', 'read(i,2) or_break missing', 'missing', 'Undeclared'),
            (LOCATIONS, 'for i in [1,2,0,3] {', 'i:=0; {', 'read(i,1) or_continue', 'only allowed'),
            (LABELS, 'error(s) or_return', 'miss(s,5) or_return', 'miss(s,5) or_return', "'bool' to 'Err'"),
        ]:
            for newline in ('\n','\r\n'):
                with self.subTest(newline=newline, blame=blame):
                    src = fixture.replace(old,new).replace('\n',newline)
                    self.source.write_text(src, newline='')
                    result = self.invoke('rust','check',flags=['-json-errors'])
                    self.assertEqual(result.returncode,1,result.stderr[:500])
                    packet = json.loads(result.stderr)
                    self.assertEqual(packet['error_count'],1,packet)
                    error, = packet['errors']
                    self.assertIn(message,error['msgs'][0])
                    self.assertNotIn('__thor_',str(error))
                    prefix = src[:src.index(blame)]
                    line = prefix.count('\n')+1
                    col = len(prefix.rsplit('\n',1)[-1].encode('utf-16-le'))//2+1
                    start = len(prefix.encode())
                    self.assertEqual(error['pos'],dict(file=str(self.source),line=line,column=col,
                        end_line=line,end_column=col+len(blame),offset=start,end_offset=start+len(blame)))

    def test_tracked_string_cleanup_before_each_exit(self):
        src = PREFIX + '''take :: proc(s:^int, n,cut:int) -> (int,bool) {
    s^=s^*10+n
    return n, n!=cut
}
trial :: proc(s:^int,cut:int)->(value:int,ok:bool){
    value = 77
    defer record("fn", #branch_location)
    for i in 0..<1 {
        defer record("loop", #branch_location)
        value = int(f"{(take(s,1,cut) or_continue)}" in
                    f"{(take(s,2,cut) or_break)}"..<f"{(take(s,3,cut) or_return)}")
    }
    return value,true
}
main :: proc(){
    for cut in 0..<4 {
        log := 0
        value,ok := trial(&log,cut)
        fmt.println(log,value,ok)
    }
}
'''
        def where(kind, token):
            line, = [n for n,t in enumerate(src.splitlines(),1) if token in t]
            col = src.splitlines()[line-1].index(token)+1
            return f'{kind}|{self.source}|{line}|{col}|trial'
        normal = where('fn','return value,true')
        fall = src.splitlines().index('    }')+1
        expected = [f'loop|{self.source}|{fall}|5|trial', normal, '123 0 true',
                    where('loop','take(s,1'), normal, '1 77 true',
                    where('loop','take(s,2'), normal, '12 77 true',
                    where('loop','take(s,3'), where('fn','take(s,3'), '123 77 false']
        for flags in PROFILES:
            with self.subTest(flags=flags):
                actual = self.run_source(src,[*flags,'--track-allocations=basic'])
                self.assertEqual(actual,expected)

    def test_optional_sources_and_multiple_values(self):
        src = PREFIX + '''many :: proc(n:int)->(int,int,bool){ return 1,1,n!=3 }
add :: proc(x,y:int)->int { return x+y }
probe :: proc(n:int) -> (v:int,ok:bool) {
    v = 77
    table := make(map[int]int)
    defer delete(table)
    table[0]=3
    table[2]=3
    table[3]=3
    u:union{int,string} = 1
    if n == 2 { u="absent" }
    for i in 0..<2 {
        if i == 1 { v=66; break }
        v = int(add((many(n) or_return)) in (u.(int) or_break)..<(table[n] or_continue))
        break
    }
    return v,true
}
main :: proc(){
    for n in 0..<4 { v,ok:=probe(n); fmt.println(v,ok) }
}
'''
        for flags in PROFILES:
            with self.subTest(flags=flags):
                actual = self.run_source(src,[*flags,'--track-allocations=basic'])
                self.assertEqual(actual,['1 true','66 true','77 true','77 false'])

    def test_optional_extrema_nested_in_a_tagged_operand(self):
        # First fail in the inner call, then in min itself (empty view),
        # then at the upper bound. Later failures may never win.
        src = PREFIX + '''start :: proc(n:int)->(int,bool){return n==2 ? 2 : 0,n!=1}
stop :: proc(n:int)->(int,bool){return 9,n==0}
trial :: proc(n:int)->(v:int,ok:bool){
    xs := [3,4]
    v = 77
    for i in 0..<2 {
        if i == 1 { v=66; break }
        v = int((min(..xs[(start(n) or_break):]) or_return) in 0..<(stop(n) or_continue))
        break
    }
    return v,true
}
main :: proc(){ for n in 0..<4 { v,ok:=trial(n); fmt.println(v,ok) } }
'''
        for flags in PROFILES:
            with self.subTest(flags=flags):
                actual = self.run_source(src,flags)
                self.assertEqual(actual,['1 true','77 true','77 false','66 true'])

    def test_helper_families_preserve_both_value_and_location(self):
        fixture = PREFIX + '''maybe :: proc(s:^int,cut,n:int)->(int,bool){s^=s^*10+n;return n, n!=cut}
trial :: proc(s:^int,cut:int)->(v:int,ok:bool){
    v=77
    xs:=[2,4,6,8]
    for i in 0..<2 {
        if i==1 { v=66; break }
        defer record("loop", #branch_location)
        v = EXPR
        break
    }
    return v,true
}
main :: proc(){
    for cut in 0..<4 { log:=0; v,ok:=trial(&log,cut); fmt.println(log,v,ok) }
}
'''
        a = '(maybe(s,cut,1) or_return)'
        b = '(maybe(s,cut,2) or_break)'
        c = '(maybe(s,cut,3) or_continue)'
        for expr, value in [
            (f'max(**[{a},{b}],{c})', 3),
            (f'(min({a},..xs[{b}:{c}]) or_else 0)', 1),
            ('len(f"{'+a+'}{'+b+'}{'+c+'}")', 3),
            (f'xs[{a}+{b}-{c}-1]', 8),
            ('(switch '+a+' { case 1: int('+b+' in 0..<'+c+'); case: 0 })', 1),
        ]:
            src = fixture.replace('EXPR', expr)
            lines = src.splitlines()
            line = lines.index('        v = '+expr)+1
            sites = [f'loop|{self.source}|{line}|{lines[line-1].index(site)+2}|trial'
                     for site in (a,b,c)]
            expected = [f'loop|{self.source}|{line+1}|9|trial', f'123 {value} true',
                        sites[0], '1 77 false', sites[1], '12 77 true', sites[2], '123 66 true']
            for flags in PROFILES:
                with self.subTest(expr=expr,flags=flags):
                    actual = self.run_source(src,[*flags,'--track-allocations=basic'])
                    self.assertEqual(actual,expected)

    def test_loop_only_then_a_different_expression_in_the_same_frame(self):
        # The first expression has no return channel, although one operand
        # has an enum error. The second handles a different status type and
        # must not reuse an earlier iteration's failure site.
        src = PREFIX + '''Error :: enum { Good, Missing }
first :: proc(n:int)->(int,Error){return 1,n==0 ? .Missing : .Good}
second :: proc(n:int)->(int,bool){return 2,n!=2}
third :: proc(n:int)->(int,bool){return 3,n!=1}
trial :: proc(last:int)->(v:int,ok:bool){
    for n in 0..<3 {
        defer record("loop",#branch_location)
        v += int((first(n) or_continue) in 0..<(second(n) or_break))
        v += int((second(n) or_continue) in 0..<(third(last) or_return))
    }
    return v,true
}
main :: proc(){ for mode in [0,1] { v,ok:=trial(mode); fmt.println(v,ok) } }
'''
        def where(site):
            line, = [i for i,s in enumerate(src.splitlines(),1) if site in s]
            col = src.splitlines()[line-1].index(site)+1
            return f'loop|{self.source}|{line}|{col}|trial'
        fall = src.splitlines().index('    }')+1
        expected = [where('first(n)'),f'loop|{self.source}|{fall}|5|trial',
                    where('second(n) or_break'),'2 true',
                    where('first(n)'),where('third(last)'),'1 false']
        for flags in PROFILES:
            with self.subTest(flags=flags):
                actual = self.run_source(src,flags)
                self.assertEqual(actual,expected)
