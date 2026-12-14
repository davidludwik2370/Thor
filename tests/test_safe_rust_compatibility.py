"""Small paired, executable safe Rust and Thor ownership tests.

Check the failure category on both sides. Only run valid examples.
A Rust compile failure does not by itself establish a Thor memory bug.
"""
from dataclasses import dataclass
import itertools
import json
import shutil
import subprocess
import unittest
from tests import test_project_ownership_flow as flow
from tests import test_project_contract_composition as composition
from tests import test_rust_compiler as base


@dataclass(frozen=True)
class Pair:
    name: str
    rust: str
    thor: str
    rust_change: tuple
    thor_change: tuple
    code: str = 'E0505'
    reason: str = 'contract:'

    def invalid(self, lang):
        good = getattr(self, lang)
        before, after = getattr(self, lang+'_change')
        if good.count(before) != 1 or before == after:
            raise ValueError((self.name, before))
        return good.replace(before, after)


def single(name, rust, helper, body, rust_change, thor_change, code='E0505'):
    return Pair(name, rust, 'package main\n'+helper+'\nmain :: proc(){\n'+body+'\n}\n',
                rust_change, thor_change, code)


LOCAL = [
    single('generic storage',
        """struct Bag<T>{data:Vec<T>}
fn first<T>(b:&Bag<T>)->&T { &b.data[0] }
fn main(){let b=Bag{data:vec![7]}; let v=first(&b); assert_eq!(*v,7);}""",
        """Bag :: struct($T:typeid) { data:[]T }
@(contract={.read(b.data),.return_view(b.data)})
first :: proc(b:Bag(int))->[]int { return b.data[:1] }""",
        """b:=Bag(int){data=make([]int,2)}
b.data[0]=7
v:=first(b)
if v[0]!=7 { panic("first") }
delete(b.data)""",
        ('assert_eq!', 'drop(b);assert_eq!'), ('if v', 'delete(b.data); if v')),
    single('generic rows',
        """struct Grid<T>{rows:Vec<Vec<T>>}
fn main(){let g=Grid{rows:vec![vec![2];3]}; let r=&g.rows[0]; assert_eq!(r[0],2);drop(g)}""",
        """Grid :: struct($T:typeid) { rows:[][]T }
@(contract={.consume(g.rows)})
dispose :: proc(g:Grid(int)){for row in g.rows {delete(row)}; delete(g.rows)}""",
        """g:=Grid(int){rows=make([][]int,3)}
for i in 0..<len(g.rows) {g.rows[i]=make([]int,2)}
dispose(g)""",
        ('drop(g)', 'drop(g);drop(g)'), ('dispose(g)', 'dispose(g);dispose(g)'), 'E0382'),
    single('partial move',
        """struct Both{ a:Vec<i32>, b:Vec<i32> }
fn main(){let b=Both{a:vec![7],b:vec![4]};drop(b.a);assert_eq!(b.b[0],4);}""",
        """Both :: struct { a,b:[]int }
@(contract={.consume(p.a),.read(p.b),.return_view(p.b)})
take_first :: proc(p:Both)->[]int { delete(p.a); return p.b }""",
        """b:=Both{a=make([]int,1),b=make([]int,1)}
b.b[0]=4
v:=take_first(b)
if v[0]!=4 {panic("field")}
delete(b.b)""",
        ('b.b[0]','b.a[0]'), ('if v[0]', 'if b.a[0]'), 'E0382'),
    single('returned borrow',
        """fn tail(xs:&[i32])->&[i32]{&xs[1..]}
fn main(){let a=vec![2,7];let v=tail(&a);assert_eq!(v[0],7);}""",
        """@(contract={.read(xs),.return_view(xs)})
tail :: proc(xs:[]int)->(rest:[]int) { rest=xs[1:]; return }""",
        """a:=make([]int,2)
a[1]=7
v:=tail(a)
if v[0]!=7 {panic("tail")}
delete(a)""",
        ('assert_eq!', 'drop(a);assert_eq!'), ('if v','delete(a);if v')),
    single('named owner',
        """fn save()->Vec<i32>{vec![0;2]}
fn main(){let a=save();assert_eq!(a.len(),2);drop(a);}""",
        """@(contract={.return_owned})
save :: proc()->(saved:[]int) { saved=make([]int,2); return }""",
        """a:=save()
if len(a)!=2 {panic("owner")}
delete(a)""",
        ('drop(a);', 'drop(a);drop(a);'), ('delete(a)','delete(a);delete(a)'), 'E0382'),
    single('cursor',
        """fn main(){let a=vec![7,4,3];let mut iter=a.iter();iter.next();let v=iter.next().unwrap();assert_eq!(*v,4);}""",
        """Cursor :: struct { rest:[]int }
@(contract={.read(c.rest),.return_view(r.rest,c.rest)})
advance :: proc(c:Cursor)->(r:Cursor){return Cursor{rest=c.rest[1:]}}""",
        """a:=make([]int,3)
a[1]=4
c:=advance(Cursor{rest=a[:]})
if c.rest[0]!=4 {panic("cursor")}
delete(a)""",
        ('assert_eq!', 'drop(a);assert_eq!'), ('if c.rest','delete(a);if c.rest')),
    single('callback view',
        """fn apply(a:&[i32],f:fn(&[i32])->&[i32])->&[i32]{f(a)}
fn main(){let a=vec![7,4];let v=apply(&a,|xs| &xs[1..]);assert_eq!(v[0],4);}""",
        """@(contract={.read(xs),.return_view(xs)})
Reader :: proc(xs:[]int)->[]int
@(contract={.read(a),.return_view(a)})
apply :: proc(a:[]int,f:Reader)->[]int {return f(a)}
tail :: proc(xs:[]int)->[]int {return xs[1:]}""",
        """a:=make([]int,2)
a[1]=4
v:=apply(a,tail)
if v[0]!=4 {panic("cb")}
delete(a)""",
        ('assert_eq!', 'drop(a);assert_eq!'), ('if v','delete(a);if v')),
    single('shared value',
        """use std::rc::Rc;
fn main(){let a=Rc::new(7);let b=a.clone();drop(a);assert_eq!(*b,7);}""",
        'import "thor:shared"\n@(contract={.read(x)})\nread :: proc(x:[]int){_=len(x)}',
        """a:=shared.create(7)
b:=shared.retain(a)
shared.release(a)
r:=shared.try_read(b)
if shared.get(r)!=7 {panic("shared")}
shared.release(r)
shared.release(b)
x:=make([]int,1); read(x); delete(x)""",
        ('*b,7','*a,7'), ('shared.try_read(b)','shared.try_read(a)'), 'E0382'),
    single('conditional owner',
        """fn choose(flag:bool)->Vec<i32>{
    let saved;if flag {saved=vec![4]} else {saved=vec![7,9]} saved
}
fn main(){let left=choose(true);let right=choose(false);
assert_eq!(left[0],4);assert_eq!(right[1],9);}""",
        """@(contract={.return_owned})
choose :: proc(flag:bool)->(saved:[]int) {
    if flag {saved=make([]int,1); saved[0]=4}
    else {saved=make([]int,2); saved[1]=9}
    return
}""",
        """left:=choose(true)
right:=choose(false)
if left[0]!=4 || right[1]!=9 {panic("branch")}
delete(left)
delete(right)""",
        ('saved=vec![4]', 'saved=vec![4];drop(saved)'),
        ('saved[0]=4', 'saved[0]=4;delete(saved)'), 'E0382'),
]


class SafeRustCompatibility(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    verify = flow.OwnershipFlow.verify

    def clean(self, text, *, runtime=False):
        # The compositional fallback uses the runtime startup proof, even
        # without a package import. Keep the stronger expectation on cases
        # the direct verifier handles without that dependency.
        if runtime or 'thor:workers' in text or 'thor:shared' in text:
            composition.Composition.clean(self, text)
        else:
            flow.OwnershipFlow.clean(self, text)


    def check_rust(self, pair):
        source = self.root/'case.rs'
        target = self.root/'case.exe'
        source.write_text(pair.rust)
        subprocess.run(['rustc','--edition=2021',source,'-o',target],check=True,timeout=60)
        subprocess.run([target],check=True,timeout=30)
        source.write_text(pair.invalid('rust'))
        result = subprocess.run(['rustc','--edition=2021','--emit=metadata','--error-format=json',
                                 source,'--out-dir',self.root],text=True,capture_output=True,timeout=60)
        self.assertNotEqual(result.returncode,0)
        codes = {(json.loads(line).get('code') or {}).get('code') for line in result.stderr.splitlines()}
        self.assertIn(pair.code,codes,result.stderr)

    def check_thor(self, pair):
        self.verify(pair.thor, command='run')
        self.clean(pair.thor, runtime=pair.name in {
            'generic storage', 'generic rows', 'partial move', 'named owner', 'cursor',
        })
        bad = pair.invalid('thor')
        for command in ('check', 'vet'):
            self.verify(bad, pair.reason, command=command)

    @unittest.skipUnless(shutil.which('rustc'), 'Rust reference needs rustc')
    def test_reference(self):
        for pair in LOCAL:
            with self.subTest(case=pair.name):
                self.check_rust(pair)

    def test_local(self):
        for pair in LOCAL:
            with self.subTest(case=pair.name):
                self.check_thor(pair)

    def test_named_result_cleanup_and_aliases(self):
        owner = LOCAL[4].thor
        borrowed = LOCAL[3].thor
        for program, expr, replacement in (
            (owner,'saved=make([]int,2);','x:=make([]int,2); saved=x; defer delete(x);'),
            (owner,'saved=make([]int,2);','saved=make([]int,2); defer delete(saved);'),
            (owner,'saved=make([]int,2);','saved=make([]int,2); delete(saved);'),
            (owner,'saved=make([]int,2);','saved=make([]int,2); saved=make([]int,2);'),
            (borrowed,'rest=xs[1:];','if len(xs)>2 {rest=xs[:]} ;'),
            (borrowed,'rest=xs[1:];','rest=make([]int,1);'),
            (borrowed,'rest=xs[1:];','rest=xs[:];delete(xs);'),
        ):
            with self.subTest(replacement=replacement):
                self.verify(program.replace(expr,replacement),'contract:')
        for code in (
            borrowed.replace('rest=xs[1:];','if len(xs)>2 {rest=xs[:]} else {rest=xs[1:]};'),
            owner.replace('saved=make([]int,2);','saved=make([]int,2); saved[1]=3;'),
        ):
            self.verify(code,command='run')
            self.clean(code)

    def test_named_branch_joins_need_a_live_whole_owner_on_each_path(self):
        case=next(pair for pair in LOCAL if pair.name=='conditional owner')
        for replacement in ('', 'saved=make([]int,1);defer delete(saved)',
                            'x:=make([]int,1); saved=x; defer delete(x)',
                            'saved=make([]int,1); saved=make([]int,2)',
                            'x:=make([]int,1); saved=x[:]',
                            'saved=make([]int,1); if flag {delete(saved)}'):
            with self.subTest(replacement=replacement):
                self.verify(case.thor.replace('saved=make([]int,1); saved[0]=4',replacement),
                            'contract:')
        for body in ('if flag {saved=make([]int,1)} else {saved=make([]int,1)}; saved[0]=4',
                     'saved=make([]int,1); saved[0]=4; return'):
            sample=case.thor.replace('saved=make([]int,1); saved[0]=4',body)
            self.verify(sample,command='run')
            self.clean(sample)

    def test_bounded_three_arms(self):
        # An arm can choose its own size. Every possible return must
        # supply exactly one live whole owner, even after its defers.
        arms = ('saved=make([]int,1)', 'saved=make([]int,3)', '',
                'saved=make([]int,1);defer delete(saved)')
        for choices in itertools.product(range(len(arms)),repeat=3):
            left,middle,right=(arms[i] for i in choices)
            text = """package main
@(contract={.return_owned})
pick :: proc(x:int)->(saved:[]int) {
    if x==0 { LEFT } else if x==1 { MIDDLE } else { RIGHT }
    return
}
main :: proc(){ a:=pick(0); delete(a) }
""".replace('LEFT',left).replace('MIDDLE',middle).replace('RIGHT',right)
            with self.subTest(choices=choices):
                self.verify(text,None if all(i<2 for i in choices) else 'contract:')

    def test_scalar_substitution_checks_every_layer(self):
        for case in LOCAL[:2]:
            text = case.thor.replace('Bag(int)','Bag(u8)').replace('Grid(int)','Grid(u8)').replace('[]int','[]u8')
            self.clean(text, runtime=True)
            self.verify(text,command='run')
            self.verify(text.replace('u8','^int'),'contract:')

    @unittest.skipUnless(shutil.which('rustc'), 'Rust reference needs rustc')
    def test_concurrency_reference(self):
        for pair in PARALLEL:
            with self.subTest(case=pair.name):
                self.check_rust(pair)

    def test_concurrency(self):
        for pair in PARALLEL:
            with self.subTest(case=pair.name):
                self.check_thor(pair)


def parallel(name, rust, helper, body, rust_change, thor_change, code='E0382'):
    return single(name, rust, 'import w "thor:workers"\n'+helper, body, rust_change, thor_change, code)


BUMP = 'bump :: proc(xs:[]int){xs[0]+=1}'
PARALLEL = [
    parallel('move and rejoin',
        """fn main(){let mut a=vec![4];let j=std::thread::spawn(move||{a[0]+=1;a});
let b=j.join().unwrap();assert_eq!(b[0],5);}""",
        BUMP, """a:=make([]int,1); a[0]=4
alias:=a[:]; _=alias[0]
task:=w.spawn(a,bump)
b:=w.join(task)
if b[0]!=5 {panic("join")}
delete(b)""",
        ('let b=', 'drop(a);let b='), ('b:=w.join','_=alias[0]; b:=w.join')),
    parallel('shared readers',
        """fn main(){let mut a=vec![4];std::thread::scope(|s|{
let t=s.spawn(||a[0]);let b=a[0];let c=t.join().unwrap();assert_eq!(b,c)});a[0]=0;}""",
        'read :: proc(xs:[]int){if xs[0]!=4 {panic("read")}}',
        """a:=make([]int,1); a[0]=4
r1:=w.read(a,read); r2:=w.read(a[:],read)
w.wait(r1)
_=a[0]
w.wait(r2)
a[0]=0; delete(a)""",
        ('let b=', 'a[0]=1;let b='), ('_=a[0]','a[0]=1'), 'E0502'),
    parallel('exclusive worker',
        """fn main(){let mut a=vec![4];std::thread::scope(|s|{
let t=s.spawn(||a[0]+=1);t.join().unwrap();});assert_eq!(a[0],5)}""",
        BUMP, """a:=make([]int,1); a[0]=4
v:=a[:]
j:=w.write(v,bump)
w.wait(j)
if a[0]!=5 {panic("write")}
delete(a)""",
        ('t.join()', 'println!("{}",a[0]);t.join()'), ('w.wait(j)','_=a[0]; w.wait(j)'), 'E0502'),
    parallel('reference counts',
        """use std::sync::Arc;
fn main(){let a=Arc::new(4);let b=a.clone();let weak=Arc::downgrade(&a);drop(a);
let x=weak.upgrade().unwrap();assert_eq!(*x,4);drop(b);}""",
        '', """a:=w.cell(4); b:=w.retain(a); weak:=w.downgrade(a)
w.release(a)
x:=w.upgrade(weak)
if !w.valid(x) {panic("expired")}
g:=w.read_lock(x)
if w.get(g)!=4 {panic("shared")}
w.unlock(g)
w.release(x); w.release(b); w.release(weak)""",
        ('*x,4','*a,4'), ('w.read_lock(x)','w.read_lock(a)')),
    parallel('guarded writers',
        """use std::sync::{Arc,RwLock};
fn main(){let a=Arc::new(RwLock::new(4));let b=a.clone();
let j=std::thread::spawn(move||{let mut g=b.write().unwrap();*g+=1;drop(g);});
j.join().unwrap();assert_eq!(*a.read().unwrap(),5);}""",
        """inc :: proc(c:w.Cell){ g:=w.lock(c); w.set(g,w.get(g)+1); w.unlock(g) }""",
        """a:=w.cell(4); j:=w.start_cell(a,inc); w.wait(j)
r:=w.read_lock(a); if w.get(r)!=5 {panic("writer")}
w.unlock(r); w.release(a)""",
        ('drop(g);','drop(g);*g+=1;'), ('w.unlock(g)', 'w.unlock(g); w.set(g,2)')),
    parallel('message transfer',
        """fn main(){let (tx,rx)=std::sync::mpsc::channel::<Vec<i32>>();
let j=std::thread::spawn(move||{let mut a=rx.recv().unwrap();a[0]+=1;a});
let a=vec![4];tx.send(a).unwrap();let b=j.join().unwrap();assert_eq!(b[0],5);}""",
        BUMP, """a:=make([]int,1); a[0]=4
ch:=w.channel()
task:=w.listen(ch,bump)
w.send(ch,a)
b:=w.join(task)
if b[0]!=5 {panic("message")}
delete(b)""",
        ('let b=', 'drop(a);let b='), ('b:=w.join','delete(a);b:=w.join')),
    parallel('atomic counter',
        """use std::sync::{Arc,atomic::{AtomicIsize,Ordering::SeqCst}};
fn main(){let a=Arc::new(AtomicIsize::new(4));let b=a.clone();
let j=std::thread::spawn(move||b.fetch_add(1,SeqCst));j.join().unwrap();
assert_eq!(a.load(SeqCst),5);}""",
        """inc :: proc(c:w.Counter){w.add(c,1)}""",
        """a:=w.counter(4)
j:=w.start_counter(a,inc)
w.wait(j)
if w.load(a)!=5 {panic("counter")}
w.release(a)""",
        ('a.load','b.load'), ('w.release(a)', 'w.release(a);_=w.load(a)')),
    parallel('disjoint workers',
        """fn main(){let mut a=vec![1,2,3,4];std::thread::scope(|s|{
let (l,r)=a.split_at_mut(2);let t=s.spawn(move||l[0]+=1);r[0]+=1;t.join().unwrap();});
assert_eq!(a,vec![2,2,4,4]);}""",
        BUMP, """a:=make([]int,4)
a[0]=1; a[2]=3
t:=w.split_write(a,2,bump)
w.wait(t)
if a[0]!=2 || a[2]!=4 {panic("split")}
delete(a)""",
        ('a.split_at_mut(2)', '(&mut a[..3],&mut a[2..])'),
        ('w.wait(t)', 'v:=a[2:]; v[0]=1; w.wait(t)'), 'E0499'),
    parallel('transfer needs thread-safe references',
        """use std::sync::Arc;
fn main(){let a=Arc::new(7);let b=a.clone();
let j=std::thread::spawn(move||*b);let v=j.join().unwrap();assert_eq!(v,7);}""",
        """import "thor:shared"
inspect :: proc(c:w.Cell) {
    r:=w.read_lock(c)
    if w.get(r)!=7 {panic("reference")}
    w.unlock(r)
}""",
        """c:=w.cell(7); j:=w.start_cell(c,inspect); w.release(c); w.wait(j)""",
        ('use std::sync::Arc;', 'use std::rc::Rc as Arc;'),
        ('c:=w.cell(7)', 'c:=shared.create(7)'), 'E0277'),
]

# Different syntax and failure mechanisms. Match the ownership transition
# being exercised, including a negative example with a known Rust error code.
PARALLEL += [
    parallel('nested worker payload',
        """struct Item<T>{data:Vec<T>}
struct Pair{left:Item<i32>,right:Vec<i32>}
fn main(){
  let p=Pair{left:Item{data:vec![3]},right:vec![5]};
  let j=std::thread::spawn(move||p);
  let out=j.join().unwrap();
  assert_eq!(out.left.data[0]+out.right[0],8);
}""",
        """Item :: struct($T:typeid){data:[]T}
Pair :: struct{left:Item(int),right:[]int}
inspect :: proc(p:Pair){_=p.left.data[0]+p.right[0]}""",
        """a:=make([]int,1);b:=make([]int,1);a[0]=3;b[0]=5
p:=Pair{Item(int){a},b}
j:=w.spawn(p,inspect)
out:=w.join(j)
if out.left.data[0]+out.right[0]!=8 {panic("nested payload")}
delete(out.left.data);delete(out.right)""",
        ('let out=', 'drop(p.right);let out='), ('out:=', 'delete(p.right);out:=')),
    parallel('locked snapshot',
        """use std::sync::RwLock;
fn main(){let c=RwLock::new(vec![7]);
let p=c.read().unwrap().clone();drop(c);assert_eq!(p[0],7);}""",
        'import snap "thor:worker_copy"\nBox :: struct{data:[]int}',
        """a:=make([]int,1);a[0]=7; v:=Box{a}
c:=snap.cell_copy(&v);delete(a)
g:=w.read_lock(c);p:=snap.snapshot(g);w.unlock(g);w.release(c)
if p.data[0]!=7 {panic("snapshot")}
snap.free_snapshot(p)""",
        ('drop(c);','drop(c);drop(p);'), ('if p.data','snap.free_snapshot(p);if p.data')),
    parallel('independent intervals',
        """fn main(){let mut a=[0;4];std::thread::scope(|s|{
let (l,r)=a.split_at_mut(2);
s.spawn(move||l[0]+=1);s.spawn(move||r[0]+=2);});
assert_eq!(a,[1,0,2,0]);}""",
        BUMP+'\ninc :: proc(x:[]int){x[0]+=2}',
        """a:=make([]int,4)
j:=w.write_range(a,0,2,bump)
k:=w.write_range(a,2,4,inc)
w.wait(j);w.wait(k)
if a[0]!=1 || a[2]!=2 {panic("disjoint")}
delete(a)""",
        ('a.split_at_mut(2)','(&mut a[..2],&mut a[1..])'),
        ('a,2,4,inc','a,1,4,inc'),'E0499'),
    parallel('queued result',
        """use std::sync::mpsc;
fn main(){let (tx,rx)=mpsc::sync_channel(2);
let mut v=vec![4];let j=std::thread::spawn(move||{v[0]+=1;tx.send(v).unwrap()});
let r=rx.recv().unwrap();j.join().unwrap();assert_eq!(r[0],5)}""",
        BUMP, """q:=w.queue([]int,2)
a:=make([]int,1);a[0]=4
w.submit(q,a,bump)
r:=w.receive(q);w.close(q)
if r[0]!=5 {panic("receive")}
delete(r)""",
        ('let r=', 'drop(v);let r='), ('r:=', 'delete(a);r:=')),
    parallel('atomic exchange',
        """use std::sync::atomic::{AtomicI32,Ordering};
fn main(){let c=AtomicI32::new(2);
let old=c.swap(9,Ordering::SeqCst);assert_eq!(old,2);}""",
        '', """c:=w.counter(2)
old:=w.exchange(c,9)
if old!=2 {panic("previous value")}
w.release(c)""",
        ('let old=', 'drop(c);let old='), ('old:=', 'w.release(c);old:=')),
]
