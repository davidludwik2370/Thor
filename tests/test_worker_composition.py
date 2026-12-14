"""Successful native cases run in all three build profiles. Rejections never execute."""
import unittest

from tests import test_worker_contracts as jobs

program = jobs.program
RECORD = """
Box :: struct($T:typeid){data:[]T}
Pair :: struct {left:Box(int),right:[]int,id:int}
bump :: proc(p:Pair){p.left.data[0]+=1; p.right[0]+=2}
look :: proc(p:Pair){_=p.left.data[0]; _=p.right[0]}
"""
MAKE = 'a:=make([]int,1); b:=make([]int,1); p:=Pair{left=Box(int){data=a},right=b,id=3}; '
MOVED = MAKE+'''
j:=w.spawn(p,bump); result:=w.join(j)
if result.left.data[0]!=1 || result.right[0]!=2 || result.id!=3 {panic("payload")}
delete(result.left.data);delete(result.right)
'''
PROFILES = ((), ('-disable-assert',), ('-o:speed','-disable-assert','-no-bounds-check','-no-type-assert'))


# The result row is the same shape as the poker simulation. Test partition
# coverage deterministically rather than comparing random card outcomes.
SCORE = """package main
import w "thor:workers"
Result_Value :: struct {wins,ties,losses:int}
score :: proc(out:[]Result_Value){
    for i in 0..<len(out) {
        out[i].wins+=3
        out[i].ties+=1
        out[i].losses+=2
    }
}
main :: proc(){
    stats:=make([]Result_Value,169)
    w.partition(stats,7,score)
    w.partition(stats,3,score)
    total:=0
    for i in 0..<len(stats){
        total+=stats[i].wins+stats[i].ties+stats[i].losses
    }
    if total!=2028 {panic("incorrect total")}
    delete(stats)
}
"""
COPIES_HELPERS = """import snap "thor:worker_copy"
Box :: struct{data:[]int}
inc :: proc(c:w.Shared(^Box)){
  g:=w.lock(c)
  p:=snap.snapshot(g)
  defer snap.free_snapshot(p)
  p.data[0]+=1
  snap.replace_copy(g,p)
  w.unlock(g)
}
"""
COPIES_BODY = """a:=Box{data=make([]int,2)}
c:=snap.cell_copy(&a);delete(a.data)
j:=w.start_cell(c,inc);w.wait(j)
g:=w.read_lock(c);p:=snap.snapshot(g);w.unlock(g);w.release(c)
if p.data[0]!=1 {panic("bad")}
snap.free_snapshot(p)"""
COPIES = program(COPIES_BODY,COPIES_HELPERS)

RING_HELPERS = """Packet :: struct{id:int,data:[]int}
compute :: proc(p:Packet){p.data[0]+=p.id}"""
RING_BODY = """q:=w.queue(Packet,2)
a:=Packet{1,make([]int,2)}
b:=Packet{2,make([]int,2)}
w.submit(q,a,compute);w.submit(q,b,compute)
first:=w.receive(q);w.submit(q,first,compute)
second:=w.receive(q);third:=w.receive(q);w.close(q)
if second.id!=2 || third.id!=1 || second.data[0]!=2 || third.data[0]!=2 {panic("wrong result")}
delete(second.data);delete(third.data)
ch:=w.message(Packet);reader:=w.listen(ch,compute);w.cancel(ch,reader)"""
RING = program(RING_BODY,RING_HELPERS)


class WorkerComposition(unittest.TestCase):
    setUpClass = classmethod(jobs.base.RustCompilerTests.setUpClass.__func__)
    setUp = jobs.base.RustCompilerTests.setUp
    invoke = jobs.base.RustCompilerTests.invoke
    verify = jobs.WorkerContracts.verify
    clean = jobs.WorkerContracts.clean
    reject = jobs.WorkerContracts.reject

    def exercise(self, body, helpers):
        source=program(body,helpers)
        self.clean(source)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                self.verify(source,command='run',flags=flags)

    def test_nested_specialized_payload(self):
        self.exercise(MOVED,RECORD)

    def test_record_paths_and_repeated_roots(self):
        for op in ('_=a[0]','_=p.right[0]','delete(b)','look(p)'):
            self.reject(MOVED.replace('result:=',op+'; result:='),RECORD)
        for op in ('delete(b)','b[0]=7','bump(p)'):
            self.reject(MAKE+'j:=w.read(p,look); '+op+';w.wait(j); delete(a);delete(b)',RECORD)
        same=MAKE.replace('right=b','right=a')
        for op in ('write','spawn'):
            self.reject(same+'j:=w.'+op+'(p,bump);w.wait(j);delete(a);delete(b)',RECORD)
        self.reject(MOVED.replace('data=a','data=a[:]'),RECORD)
        self.reject(MOVED.replace(';delete(result.right)',''),RECORD)
        self.exercise(same+'j:=w.read(p,look);w.wait(j);delete(a);delete(b)',RECORD)

    def test_inline_records_are_not_opaque_references(self):
        plain = """Point :: struct{x,y:int}
Row :: struct{pos:Point,marks:[2]int}
update :: proc(rows:[]Row){rows[0].pos.x+=5}"""
        body="""a:=make([]Row,2)
j:=w.write(a,update); w.wait(j)
if a[0].pos.x!=5 {panic("nested value")}
delete(a)"""
        self.exercise(body,plain)
        self.reject(body.replace('w.write','w.read'),plain)
        for ty in ('[]int','^int','string','[2][]int','[dynamic]int'):
            self.reject(body,plain.replace('[2]int',ty))

    def test_inline_and_borrowed_guards(self):
        helpers="""Count :: struct{n:int}
inc :: proc(c:w.Shared(Count)){
    g:=w.lock(c); defer w.unlock(g)
    x:=w.get(g); x.n+=1; w.set(g,x)
}
check_value :: proc(g:w.Read_Guard(Count)){x:=w.get(g);if x.n!=2 {panic("counter")}}
"""
        body="""v:=Count{n=0}; c:=w.cell(v); weak:=w.downgrade(c)
a:=w.start_cell(c,inc); b:=w.start_cell(c,inc)
w.wait(a);w.wait(b)
g:=w.read_lock(c); w.release(c)
again:=w.upgrade(weak); if w.valid(again){panic("revived")}
w.release(weak);w.release(again)
check_value(g);w.unlock(g)"""
        self.exercise(body,helpers)
        self.reject(body,helpers.replace('x:=w.get(g);if','w.unlock(g);x:=w.get(g);if'))
        self.reject(body,helpers.replace('g:=w.lock','g:=w.read_lock'))
        self.reject(body.replace('check_value(g);w.unlock(g)','w.unlock(g);check_value(g)'),helpers)

    def test_copied_graph_and_replacement(self):
        helpers, body = COPIES_HELPERS, COPIES_BODY
        self.exercise(body,helpers)
        for bad in ('delete(p.data)', 'snap.free_snapshot(p);_=p.data[0]', '_=p',
                    'alias:=p; snap.free_snapshot(p);snap.free_snapshot(alias)'):
            self.reject(body.replace('snap.free_snapshot(p)',bad),helpers)
        self.reject(body.replace('snap.cell_copy(&a)','w.cell(a)'),helpers)
        self.reject(body,helpers.replace('snap.snapshot(g)','w.get(g)'))
        self.reject(body,helpers.replace('w.lock(c)','w.read_lock(c)'))
        self.reject(body.replace('w.unlock(g)','w.unlock(g);q:=snap.snapshot(g); snap.free_snapshot(q)'),helpers)
        self.reject(body.replace('p:=snap.snapshot(g)','p:=snap.snapshot(g); snap.replace_copy(g,p)'),helpers)

    def test_scoped_parameters_and_nested_worker(self):
        helpers=jobs.BUMP+'''
nested :: proc(xs:[]int){j:=w.write(xs,bump);defer w.wait(j)}
divide :: proc(xs:[]int){w.partition(xs,3,nested)}
'''
        body='''a:=make([]int,7)
divide(a)
if a[0]!=1 || a[3]!=1 || a[5]!=1 || a[1]!=0 {panic("chunk boundaries")}
delete(a)'''
        self.exercise(body,helpers)
        for replacement in ('_=j','delete(xs); w.wait(j)','_=xs[0];w.wait(j)'):
            self.reject(body, helpers.replace('defer w.wait(j)',replacement))
        self.reject(body,helpers.replace('w.write','w.read'))
        self.reject(body,helpers.replace('w.write(xs,bump);defer w.wait(j)',
                                          'w.spawn(xs,bump);r:=w.join(j);delete(r)'))

    def test_borrowed_parameter_aliases(self):
        helpers=jobs.READ+'''
use_both :: proc(xs,ys:[]int){j:=w.read(xs,peek);ys[0]+=1; w.wait(j)}
wrap :: proc(xs,ys:[]int){use_both(xs,ys)}
'''
        for call in ('use_both(a,a)','wrap(a,b)','wrap(b,a[:])'):
            self.reject(jobs.DATA+call+';delete(a)',helpers)
        self.exercise(jobs.DATA+'c:=make([]int,1);wrap(b,c);delete(c);delete(a)',helpers)
        self.exercise('a:[2]int;j:=w.write(a[:],bump);w.wait(j);if a[0]!=1 {panic("local")}',jobs.BUMP)
        self.reject('a:[2]int;j:=w.spawn(a[:],bump);r:=w.join(j);delete(r)',jobs.BUMP)

    def test_half_open_regions(self):
        body='''a:=make([]int,6);alias:=a
j:=w.write_range(a,0,3,bump)
k:=w.write_range(alias,3,6,bump)
w.wait(k);w.wait(j)
if a[0]!=1 || a[3]!=1 {panic("ranges")}
delete(a)'''
        self.exercise(body,jobs.BUMP)
        for region in ('0,1','1,2','2,4','0,6','2,1','-1,1','0,len(a)'):
            self.reject(body.replace('3,6',region),jobs.BUMP)
        self.reject(body.replace('w.wait(k);','w.wait(k);_=a[0];'),jobs.BUMP)
        self.reject(body.replace('alias:=a','alias:=a[1:]'),jobs.BUMP)
        self.reject(body.replace('w.wait(k);','w.wait(k);delete(a);'),jobs.BUMP)
        self.reject(body.replace('k:=','w.wait(j);delete(a);k:='),jobs.BUMP)

    def test_one_shot_record_and_cancel(self):
        body=MAKE+'''
ch:=w.message(Pair); r:=w.listen(ch,bump)
w.send(ch,p)
out:=w.join(r)
if out.right[0]!=2 {panic("message")}
delete(out.left.data); delete(out.right)
'''
        self.exercise(body,RECORD)
        for bad in ('w.cancel(ch,r); w.send(ch,p)', 'w.send(ch,p); w.cancel(ch,r)',
                    'w.send(ch,p); delete(b)', 'w.send(ch,p); _=p.left.data[0]'):
            self.reject(body.replace('w.send(ch,p)',bad),RECORD)
        self.reject(body.replace('right=b','right=a'),RECORD)
        cancel='ch:=w.message(Pair);r:=w.listen(ch,bump);w.cancel(ch,r)'
        self.exercise(cancel,RECORD)
        for end in ('w.cancel(ch,r)','p:=w.join(r);delete(p.right);delete(p.left.data)'):
            self.reject(cancel+';'+end,RECORD)
        self.reject('a:=w.channel();b:=w.channel();r:=w.listen(a,bump);s:=w.listen(b,bump);w.cancel(a,s);w.cancel(b,r)',jobs.BUMP)

    def test_ring_order_reuse_and_obligations(self):
        helpers, body = RING_HELPERS, RING_BODY
        self.exercise(body,helpers)
        for before,after in (('Packet,2','Packet,1'), ('Packet,2','Packet,0'),
                 ('w.submit(q,b,compute)','w.submit(q,a,compute)'),
                 ('third:=','w.close(q);third:='),('w.close(q)','w.close(q);w.close(q)'),
                 ('w.close(q)','extra:=w.receive(q);delete(extra.data);w.close(q)'),
                 ('w.close(q)','_=first.data[0]; w.close(q)'),
                 ('w.close(q)',''), ('delete(second.data)','_=second'),
                 ('w.submit(q,b,compute)','if b.id>0 {w.submit(q,b,compute)}')):
            self.reject(body.replace(before,after),helpers)
        self.reject(body,helpers.replace('p.data[0]+=p.id','delete(p.data)'))

    def test_atomic_transitions(self):
        body="""c:=w.counter(1)
a:=w.exchange(c,4)
b:=w.compare_exchange(c,3,55)
d:=w.compare_exchange(c,4,8)
e:=w.fetch_or(c,3)
f:=w.fetch_and(c,7)
g:=w.fetch_xor(c,6)
h:=w.fetch_add(c,2)
i:=w.fetch_sub(c,3)
v:=w.load(c)
w.release(c)
if a!=1 || b || !d || e!=8 || f!=11 || g!=3 || h!=5 || i!=7 || v!=4 {panic("atomic order")}"""
        self.exercise(body,'')
        for name in ('exchange','compare_exchange','fetch_or','fetch_and','fetch_xor','fetch_add','fetch_sub'):
            call='w.'+name+'(c,1'+(',2' if name=='compare_exchange' else '')+')'
            self.reject('c:=w.counter(2);alias:=c;w.release(alias);x:='+call+';_=x')


    def test_partitioned_scores(self):
        self.clean(SCORE)
        for flags in PROFILES:
            self.verify(SCORE,command='run',flags=flags)
        for size,count in ((0,3),(1,3),(2,4),(11,3),(18,6),(19,1)):
            with self.subTest(size=size,count=count):
                source=SCORE.replace('169',str(size)).replace('stats,7,','stats,'+str(count)+',')
                source=source.replace('2028',str(size*12))
                self.verify(source,command='run')
        self.verify(SCORE.replace('w.partition(stats,7','delete(stats);w.partition(stats,7'),'contract:')

    def test_interval_matrix(self):
        # Every pair of half-open intervals over a three-element allocation.
        # The expectation is computed from concrete sets of touched indices.
        ranges=[(a,b) for a in range(4) for b in range(a,4)]
        for a,b in ranges:
            for c,d in ranges:
                with self.subTest(first=(a,b),second=(c,d)):
                    source=program(f"""xs:=make([]int,3);alias:=xs
j:=w.write_range(xs,{a},{b},update)
k:=w.write_range(alias,{c},{d},update)
w.wait(k);w.wait(j);delete(xs)""",
                        'update :: proc(xs:[]int){if len(xs)>0 {xs[0]+=1}}')
                    overlap=set(range(a,b)).intersection(range(c,d))
                    self.verify(source,'contract:' if overlap else None)

    def test_queue_branch_and_loop(self):
        helpers=jobs.BUMP
        body="""q:=w.queue([]int,1)
for i in 0..<3 {
    a:=make([]int,1)
    w.submit(q,a,bump)
    b:=w.receive(q)
    if b[0]!=1 {panic("queue")}
    delete(b)
}
w.close(q)"""
        self.exercise(body,helpers)
        self.reject(body.replace('b:=w.receive(q)','if i==1 {continue};b:=w.receive(q)'),helpers)
        self.reject(body.replace('w.submit(q,a,bump)','if i==0 {w.submit(q,a,bump)} else {delete(a)}'),helpers)
        self.reject(body.replace('delete(b)','_=b'),helpers)

    def test_ownership_errors_in_release_and_vet(self):
        overlap=program('a:=make([]int,4);j:=w.write_range(a,0,3,bump);k:=w.write_range(a,2,4,bump);w.wait(j);w.wait(k);delete(a)',jobs.BUMP)
        for bad in (program(MOVED.replace('result:=','delete(b);result:='),RECORD),
                    COPIES.replace('snap.free_snapshot(p)\n}', 'snap.free_snapshot(p);_=p.data[0]\n}'),
                    overlap,RING.replace('w.close(q)','_=a.data[0];w.close(q)')):
            for flags in PROFILES:
                with self.subTest(text=bad,flags=flags):
                    self.verify(bad,'contract:',command='build',flags=flags)
            self.verify(bad,'contract:',command='vet')

    def test_queue_prefixes(self):
        # All 60 nonempty submit/receive prefixes of length <=4 at capacities
        # one and two. The model keeps a list of concrete outstanding names.
        import itertools
        for capacity in (1,2):
            for n in range(1,5):
                for choices in itertools.product('sr',repeat=n):
                    with self.subTest(capacity=capacity,choices=choices):
                        code=[f'q:=w.queue([]int,{capacity})','alias:=q']
                        outstanding=[]
                        valid=True
                        for i,operation in enumerate(choices):
                            target='alias' if i%2 else 'q'
                            if operation=='s':
                                valid &= len(outstanding)<capacity
                                code.extend([f'a{i}:=make([]int,1)',f'w.submit({target},a{i},bump)'])
                                outstanding.append(i)
                            else:
                                if outstanding:
                                    outstanding.pop(0)
                                else:
                                    valid=False
                                code.extend([f'r{i}:=w.receive({target})',f'delete(r{i})'])
                        for i in outstanding:
                            code.extend([f'e{i}:=w.receive(q)',f'delete(e{i})'])
                        code.append('w.close(alias)')
                        self.verify(program('\n'.join(code),jobs.BUMP),None if valid else 'contract:')

    def test_snapshot_source_lifetime_and_handle_boundary(self):
        for name in ('snap', 'protected_copy'):
            with self.subTest(snapshot_package=name):
                text = COPIES.replace('import snap ', f'import {name} ').replace('snap.', name + '.')
                release = f'{name}.free_snapshot(p)\n}}'
                missing = text.replace(release, '}')
                stale = text.replace(release, f'{name}.free_snapshot(p);_=p.data[0]\n}}')
                self.verify(missing, 'Call free_snapshot once', command='build', at=f'{name}.snapshot(g)')
                self.verify(stale, 'before calling free_snapshot', command='build', at='p.data[0]')
        for label,bad in (
            ('freed source',COPIES.replace('c:=snap.cell_copy(&a);delete(a.data)',
                                         'delete(a.data);c:=snap.cell_copy(&a)')),
            ('stale replacement',COPIES.replace('snap.replace_copy(g,p)',
                                             'snap.free_snapshot(p);snap.replace_copy(g,p)')),
            ('stale read',COPIES.replace('snap.free_snapshot(p)\n}', 'snap.free_snapshot(p);_=p.data[0]\n}')),
            ('release field',COPIES.replace('w.unlock(g);w.release(c)','delete(p.data);w.unlock(g);w.release(c)')),
            ('indirect',COPIES.replace('c:=snap.cell_copy(&a)','f:=snap.cell_copy;c:=f(&a)')),
        ):
            with self.subTest(label=label):
                self.verify(bad,'contract:')
