"""Independent source observations for the selected proofs. Negative variants must
both compile and give an observation incompatible with the original contract.
"""
from dataclasses import replace
from . import checks as ch


def variant(base, label, edits, changes):
    text = base.source
    for before, after in edits:
        ch.require(text.count(before) == 1, 'ambiguous edit '+before)
        text = text.replace(before, after)
    rows = list(base.lines)
    for i, line in changes.items():
        ch.require(rows[i] != line, 'ineffective control')
        rows[i] = line
    ch.require(text != base.source and changes, 'missing control')
    return replace(base, name=base.name+'-'+label, source=text, lines=tuple(rows))


def execute(case, policies=('normal',), profiles=ch.PROFILES):
    yield from ch.jobs(case, ('build', 'run', 'transpile'), profiles, policies)


def refuse(case, policies=('normal',)):
    # The check command has no optimizer. Exercise -o via build.
    yield from ch.jobs(case, ('check',), ('checked','debug','no-assert'), policies)
    yield from ch.jobs(case, ('build',), ch.PROFILES, policies)


def order():
    case = ch.Case('operands', '9.2', '''package main
import "core:fmt"

history: int
mark :: proc(site, value: int) -> int {
    history = 10 * history + site
    return value
}
Fn :: proc(a, b: int) -> int
add :: proc(a, b: int) -> int { return mark(4, a+b) }
sub :: proc(a, b: int) -> int { return mark(5, a-b) }
selected: Fn
replace :: proc() -> int {
    selected = sub
    return mark(2, 7)
}
lookup :: proc() -> Fn { mark(1, 0); return selected }
part :: proc(ok: bool) -> (int, bool) { return mark(2, 9), ok }
attempt :: proc(ok: bool) -> bool {
    v := add(mark(1, 1), (part(ok) or_return) + mark(3, 3))
    return v == 13
}
main :: proc() {
    selected = add
    v := lookup()(replace(), mark(3, 2))
    before := history
    w := selected(7,2)
    fmt.println(before, v, history, w)
    history = 0
    x := [2]int{8, 9}
    y := [2]int{5, 6}
    a := x[:]
    i := 0
    a[mark(1,i)], i, a, a[mark(2,-2)] = mark(3,21), 1, y[:], mark(4,22)
    fmt.println(history, i, x, y, a)
    cases := [2]bool{false, true}
    for ok in cases {
        history = 0
        done := attempt(ok)
        fmt.println(history, done)
        history = 0
        b := mark(1, int(ok)) == 1 && mark(2, 1) == 1 || mark(3, 0) == 1
        fmt.println(history, b)
    }
}
''', (
        '1234 9 12345 5', '1234 1 [22, 9] [5, 6] [5, 6]',
        '12 false', '13 false', '1234 true', '12 true',
    ))
    yield from execute(case)
    for bad in (
        variant(case, 'duplicate', [('mark(1, 0);', 'mark(1, 0); mark(1, 0);')],
                {0: '11234 9 112345 5'}),
        variant(case, 'omit', [('mark(1, 0); ', '')], {0: '234 9 2345 5'}),
        variant(case, 'late-target', [('v := lookup()(replace(),', 'z := replace()\n    v := lookup()(z,')],
                {0: '2135 5 21355 5'}),
        variant(case, 'hoisted', [('v := add(mark(1, 1), (part(ok) or_return) + mark(3, 3))',
                                   'm := mark(3, 3)\n    v := add(mark(1, 1), (part(ok) or_return) + m)')],
                {2: '312 false', 4: '3124 true'}),
        variant(case, 'late-place', [('    a[mark(1,i)]', '    a = y[:]\n    a[mark(1,i)]')],
                {1: '1234 1 [8, 9] [22, 6] [22, 6]'}),
        variant(case, 'opposite-stores', [('3,21', '3,22'), ('4,22', '4,21')],
                {1: '1234 1 [21, 9] [5, 6] [5, 6]'}),
        variant(case, 'eager', [('b := mark(1, int(ok)) == 1 && mark(2, 1) == 1 || mark(3, 0) == 1',
                                 'g := mark(1, int(ok))\n        r := mark(2, 1)\n        b := g == 1 && r == 1 || mark(3, 0) == 1')],
                {3: '123 false'}),
    ):
        yield from execute(bad, profiles=('checked',))



def cleanup():
    case = ch.Case('exits', '9.3', '''package main
import "core:fmt"
history: int
visit :: proc(i: int) { history = history * 10 + i }
path :: proc(mode: int) -> (out: int) {
    x := 1
    defer visit(x)
    outer: for i in 0..<2 {
        defer visit(2+i)
        for {
            defer visit(4)
            switch mode {
            case 0:
                if i == 0 {
                    defer visit(5)
                    x = 9
                    continue outer
                }
                break outer
            case 1:
                defer visit(6); defer visit(3)
                x = 8
                return 12
            case 2: defer visit(8); fallthrough
            case:
                defer visit(5)
                break outer
            }
        }
    }
    visit(7)
    return 13
}
snap :: proc() -> int {
    v := 7
    defer v = 9
    return v
}
reload :: fn() -> (v: int) {
    v = 7
    defer v += 2
    return
}
generic :: fn(n: $T) -> (v: T) {
    v = n
    defer v += 2
    return
}
mixed :: fn(n: int) -> (v: int, xs: []int) {
    v = n
    xs = make([]int, 1)
    defer v += 2
    return
}
owner :: fn(flag: bool) -> (out: []int) {
    a := make([]int, 2)
    b := make([]int, 3)
    if flag {
        defer delete(a)
        defer out = b
        return a
    }
    defer delete(b)
    return a
}
main :: proc() {
    for i in 0..<4 {
        history = 0
        v := path(i)
        fmt.println(history, v)
    }
    m, xs := mixed(7)
    defer delete(xs)
    fmt.println(snap(), reload(), generic(7), #run generic(7), m)
    a := owner(false)
    b := owner(true)
    defer delete(a)
    defer delete(b)
    fmt.println(len(a), len(b))
}
''', (
        '5424379 13', '36428 12', '854271 13', '54271 13', '7 7 9 9 9', '2 3',
    ))
    yield from execute(case)
    for bad in (
        variant(case, 'fifo', [('defer visit(6); defer visit(3)', 'defer visit(3); defer visit(6)')],
                {1:'63428 12'}),
        variant(case, 'early-read', [('defer visit(x)', 'saved := x\n    defer visit(saved)')],
                {0:'5424371 13', 1:'36421 12'}),
        variant(case, 'outer-stop', [('continue outer', 'break outer')], {0:'54279 13'}),
        variant(case, 'wrong-owner', [('defer delete(a)\n        defer out = b',
                                       'defer delete(b)\n        defer out = a')], {5:'2 2'}),
        variant(case, 'snapshot', [('defer v += 2\n    return\n}\nowner', 'v += 0\n    return\n}\nowner')],
                {4:'7 7 9 9 7'}),
    ):
        yield from execute(bad, profiles=('checked',))
    for name,source,error in (
        ('dead-row',case.source.replace('defer delete(a)','defer delete(b)',1),
         ch.Locations(((56,'thor/fn-owner-cleanup',"named allocation 'a'"),
                       (61,'thor/fn-safety',"cannot return result 'out'")),2)),
        ('ineffective',case.source.replace('defer v += 2','defer v = 9',1),
         ch.Error(41,"will not affect the value",None,11)),
    ):
        yield from refuse(ch.Case(name,'9.3',source,error=error))



STAGED = """package main
import "core:fmt"

seed :: fn(n: int) -> int { n*3 }
left :: fn(n: int) -> int { n+1 }
right :: fn(n: int) -> int { 2*n }
mix :: fn(x, y: int) -> int { 100*x + y }
row :: fn(n: int) -> []int {
    xs := make([]int, 2)
    xs[0] = n
    xs[1] = n+1
    return xs
}
SHARED :: #run seed(5)
FIRST :: #run left(SHARED)
SECOND :: #run right(SHARED)
RESULT :: #run mix(FIRST, SECOND)
main :: proc() {
    runtime := #runtime seed(5)
    value := #runtime mix(left(runtime),right(runtime))
    a := #run row(RESULT)
    b := #run row(RESULT)
    defer delete(a)
    defer delete(b)
    a[0] = 77
    fmt.println(SHARED, RESULT, value, a, b)
}
"""
MODES = tuple(ch.CONFIG['modes'])


def staged(seed):
    n = 3*seed
    x = 100*(n+1) + 2*n
    return ch.Case('schedule-'+str(seed),'9.4', STAGED.replace('seed(5)',f'seed({seed})'),
                   (f'{n} {x} {x} [77, {x+1}] [{x}, {x+1}]',))


def staging():
    case = staged(5)
    yield from execute(case, MODES)
    yield from execute(staged(8), MODES, ('checked',))
    swap = 'FIRST :: #run left(SHARED)\nSECOND :: #run right(SHARED)'
    permuted = replace(case,name='other-topology',source=case.source.replace(swap,'\n'.join(reversed(swap.splitlines()))))
    yield from execute(permuted, MODES, ('checked',))
    wrong = variant(case,'dependency',[('mix(FIRST, SECOND)','mix(SECOND, FIRST)')],
                    {0:'15 3016 1630 [77, 3017] [3016, 3017]'})
    yield from execute(wrong, profiles=('checked',))
    refused = ch.Case('required-failure', '9.4', """package main
fail :: proc(i: int) -> int {
    if i == 0 { panic("bad operand") }
    return i*2
}
X :: #run fail(0)
main :: proc() { _ = X }
""",
                       error=ch.Error(6, 'bad operand', None, 6))
    yield from ch.jobs(refused,('check','build'),('checked',), MODES)



def callbacks():
    case = ch.Case('specialize', '9.5', '''package main
import "core:fmt"
import "core:slice"
import ti "thor:intrinsics"

Copy :: fn([]int) -> []int
clone_row :: fn(xs: []int) -> []int { slice.clone(xs) }
double :: fn(xs: []int) -> []int {
    ys := slice.clone(xs)
    for &y in ys { y *= 2 }
    return ys
}
apply :: fn(xs: []$T, cb: fn([]T)->[]T) -> []T { cb(xs) }
pass :: fn(x: $T) -> T { x }
forward :: fn(xs: []int, f: Copy) -> []int { apply(xs, pass(f)) }
measure :: proc(x: $T) -> (first: T, second: T) { return x+2, x*3 }
box :: proc(x: $T, f: proc(T)->(first: T, second: T), $R: typeid = ti.result_type_of(f(x))) -> R {
    a,b := f(x)
    return R{a,b}
}
Names :: struct { a, b: int }
Alias :: measure
main :: proc() {
    u := box(i32(7), Alias)
    v := box(int(4), measure, Names)
    fmt.println(u.first, u.second, v.a, v.b)
    cb: Copy = clone_row
    xs := [2]int{3,4}
    a := forward(xs[:], cb)
    cb = double
    b := forward(xs[:], cb)
    c := #run forward([]int{3,4}, double)
    defer delete(a)
    defer delete(b)
    defer delete(c)
    a[0] = 9
    b[1] = 5
    fmt.println(xs, a, b, c)
}
''', (
        '9 21 6 12','[3, 4] [9, 4] [6, 5] [6, 8]',
    ))
    yield from execute(case)
    yield from execute(case, tuple(m for m in MODES if m!='normal'), ('checked',))
    for bad in (
        variant(case, 'late-target',[('cb: Copy = clone_row','cb: Copy = double')],
                {1:'[3, 4] [9, 8] [6, 5] [6, 8]'}),
        variant(case, 'wrong-slot',[('R{a,b}', 'R{b,a}')], {0:'21 9 12 6'}),
        variant(case, 'wrong-static',[('3,4}, double)', '3,4}, clone_row)')],
                {1:'[3, 4] [9, 4] [6, 5] [3, 4]'}),
    ):
        yield from execute(bad, profiles=('checked',))
    for name, old, new, refusal in (
        ('returned-view', 'slice.clone(xs) }', 'xs }',
         ch.Error(7, 'cannot return borrowed storage',None,31)),
        ('result-type', 'a, b: int','a: int, b: bool',
         ch.Error(25, 'field types, in order',None,10)),
    ):
        yield from refuse(ch.Case(name,'9.5',case.source.replace(old,new),error=refusal))



def selection():
    case = ch.Case('select','9.6','''package main
import "core:fmt"
import ti "thor:intrinsics"

events: int
mark :: proc() -> int {
    events += 1
    return 4
}
concrete :: proc(x: int) -> int { return 10+x }
general :: proc(x: $T) -> T where T in [int, i32] { return 20+x }
pick :: proc{general, concrete}
main :: proc() {
    A :: ti.result_type_of(pick(mark()))
    B :: ti.result_type_of(pick(i32(mark())))
    fmt.println(events, A==int, B==i32)
    a := pick(mark())
    b := pick(i32(mark()))
    fmt.println(a, b, events)
}
''',('0 true true','14 24 2'))
    yield from execute(case)
    first = case.source.index('concrete ::')
    second = case.source.index('general ::')
    end = case.source.index('pick ::')
    swapped = case.source[:first]+case.source[second:end]+case.source[first:second]+case.source[end:]
    for i, text in enumerate((case.source.replace('general, concrete','concrete, general'),
                              swapped,swapped.replace('general, concrete','concrete, general'))):
        yield from execute(replace(case,name='permute-'+str(i),source=text), profiles=('checked',))
    for control in (
        variant(case,'executed',[('A :: ti.', '_ = mark()\n    A :: ti.')],{0:'1 true true',1:'14 24 3'}),
        variant(case,'fallback',[('pick(mark())\n    b', 'general(mark())\n    b')],{1:'24 24 2'}),
    ):
        yield from execute(control, profiles=('checked',))
    for name, text, msg in (
        ('tie','''package main
a :: proc(v: i32) -> int { return 1 }
b :: proc(v: i64) -> int { return 2 }
pick :: proc{a,b}
main :: proc() {
    _ = pick(1)
}
''',"Ambiguous procedure group call 'pick'"),
        ('unsatisfied','''package main
a :: proc(v: $T) -> int where T in [int, i32] { return 1 }
b :: proc(v: f32) -> int { return 2 }
pick :: proc{a,b}
main :: proc() {
    _ = pick(true)
}
''',"No procedures or ambiguous call for procedure group 'pick'"),
    ):
        for i, source in enumerate((text,text.replace('a,b','b,a'))):
            yield from refuse(ch.Case(name+'-'+str(i),'9.6',source,error=ch.Error(6,msg,None,9)))



MEMO = '''package main
import "core:fmt"
DATA :: #load("x.bin")
work :: proc() -> int { return int(DATA[0])+2 }
VALUE :: #run work()
main :: proc() {
    fmt.println("value", VALUE)
}
'''


def cache():
    plain = MEMO.replace('DATA :: #load("x.bin")','DATA :: [1]u8{4}')
    base = ch.Case('remember','9.7',plain,('value 6',))
    yield from execute(base)
    yield from execute(variant(base,'operand',[('+2','+3')],{0:'value 7'}),profiles=('checked',))
    yield from refuse(ch.Case('invalidated','9.7',plain.replace('DATA :: [1]u8{4}', 'DATA : [1]u8'),
                              error=ch.Error(4, "runtime storage 'DATA'",None,36)))



def transformations():
    case = ch.Case('nested','9.8','''package main
import "core:fmt"

log: int
base :: proc(xs: []int) -> []int { log=log*10+1; return xs[1:] }
bound :: proc(xs: []int,i: int) -> int {
    log=log*10+2
    xs[2]+=5
    return i
}
rep :: proc($text: string,$n: int) -> string { return n*text }
main :: proc() {
    xs := [4]int{1,3,7,11}
    x :> base(xs[:])[bound(xs[:],-2)]
    y: int = base(xs[:])[bound(xs[:],-3)]
    fmt.println(log,x,y,xs)
    small :> "ab"*5
    other :> 5*"ab"
    fmt.println(small,other,len(0*"xy"),len("xy"*0),len(""*99))
    fmt.println(rep("π*",7),rep("a",0)=="")
}
''', (
        '1212 12 3 [1, 3, 17, 11]', 'ababababab ababababab 0 0 0','π*'*7+' true',
    ))
    yield from execute(case)
    for changed in (
        variant(case,'bound',[('xs[:],-2','xs[:],-1')],{0:'1212 11 3 [1, 3, 17, 11]'}),
        variant(case,'base',[('return xs[1:]','return xs[:]'),('xs[:],-3','xs[:],-4')],
                {0:'1212 12 1 [1, 3, 17, 11]'}),
        variant(case,'dropped-bit',[('"ab"*5','"ab"*4')],{1:'abababab ababababab 0 0 0'}),
        variant(case,'moved',[('x :> base(xs[:])[bound(xs[:],-2)]',
                              'i := bound(xs[:],-2)\n    x :> base(xs[:])[i]')],
                {0:'2112 12 3 [1, 3, 17, 11]'}),
    ):
        yield from execute(changed,profiles=('checked',))
    for label,count,msg in (('negative',-1,'requires a nonnegative count'),
                            ('limit',16777217,'exceeds the 16 MiB')):
        yield from refuse(ch.Case(label,'9.8','package main\nY :: "a"*'+str(count)+'\nmain :: proc() {}\n',
                                  error=ch.Error(2,msg,None,6)))



DELIVERY = '''package main
import "core:fmt"
import "core:os"
main :: proc() {
    fmt.println(len(os.args),os.args[1],os.args[2])
    os.exit(23)
}
'''
EDIT = '''package main
// Keep this spelling in the comment. Spare::
Spare::distinct int
Used::enum{one}
main::proc(){show()}
'''
COMPANION = '''package main
import "core:fmt"
show::proc(){
    when #config(EXTRA,false) {
        fmt.println(int(Used.one)+7)
    } else {
        fmt.println(3)
    }
}
'''


def delivery():
    body = DELIVERY.replace('    os.exit(23)\n','').replace('len(os.args),os.args[1],os.args[2]',
                                                           'len(os.args), (6 * 7)')
    base = ch.Case('handoff','9.9',body,('1 42',))
    yield from execute(base)
    yield from execute(variant(base,'operand',[('6 * 7','6 + 7')],{0:'1 13'}),profiles=('checked',))


