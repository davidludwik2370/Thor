"""Checked worker protocols. Only run positive programs, also without assertions."""
import itertools
import os
import re
import shutil
import subprocess
import unittest

from tests import test_safe_rust_compatibility as pairs
from tests import test_rust_compiler as base


def program(body, helpers=''):
    return ('package main\nimport w "thor:workers"\n' + helpers + '\n'
            'main :: proc(){\n' + body + '\n}\n')


BUMP = pairs.BUMP
READ = 'peek :: proc(xs:[]int){_=xs[0]}'
DATA = 'a:=make([]int,4); b:=a[:]; _=b[0]; '
STRESS = program("""
a:=w.counter(0)
w.store(a,4)
j:=w.start_counter(a,inc)
k:=w.start_counter(a,inc)
w.wait(k); w.wait(j)
if w.load(a)!=204 {panic("lost update")}
w.release(a)

c:=w.cell(1)
one:=w.start_cell(c,add)
two:=w.start_cell(c,add)
w.wait(one); w.wait(two)
weak:=w.downgrade(c)
reader:=w.read_lock(c)
w.release(c)
last:=w.upgrade(weak)
if w.valid(last) {panic("revived")}
w.release(last); w.release(weak)
if w.get(reader)!=3 {panic("pin")}
w.unlock(reader)

data:=make([]int,4)
part:=w.split_write(data,2,bump)
w.wait(part)
ch:=w.channel()
r:=w.listen(ch,bump)
w.send(ch,data)
m:=w.join(r)
t:=w.spawn(m,bump)
end:=w.join(t)
if end[0]!=3 || end[2]!=1 {panic("handoff")}
delete(end)
""", BUMP+"""
inc :: proc(c:w.Counter){for i in 0..<100 {w.add(c,1)}}
add :: proc(c:w.Cell){g:=w.lock(c); defer w.unlock(g); w.set(g,w.get(g)+1)}
""")


class WorkerContracts(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    verify = pairs.flow.OwnershipFlow.verify
    clean = pairs.composition.Composition.clean

    def reject(self, body, helpers='', error='contract:'):
        with self.subTest(body=body, helpers=helpers):
            self.verify(program(body, helpers), error)

    def test_readers_block_mutation_and_free_through_aliases(self):
        for op in ('b[0]=4','a[0]+=1','delete(a)','bump(a)','bump(b[1:])',
                   'copy(b,a)','t:=w.write(b,bump); w.wait(t)',
                   't:=w.spawn(a,bump); y:=w.join(t); delete(y)'):
            self.reject(DATA+'r:=w.read(a,peek); s:=w.read(b,peek); w.wait(r); '+
                        op+'; w.wait(s); delete(a)',READ+'\n'+BUMP)
        self.reject(DATA+'j:=w.read(a,change); w.wait(j); delete(a)',
                    BUMP+'\nchange :: proc(x:[]int){bump(x)}')
        self.reject(DATA+'j:=w.read(a,change); w.wait(j); delete(a)',
                    'change :: proc(x:[]int){copy(x,x)}')

    def test_exclusive_and_moved_owners(self):
        for op in ('_=b[0]', 'peek(a)', 'bump(b)', 'delete(a)',
                   'k:=w.read(b,peek); w.wait(k)', 'k:=w.write(b,bump); w.wait(k)'):
            self.reject(DATA+'j:=w.write(a,bump); '+op+'; w.wait(j); delete(a)',READ+'\n'+BUMP)
        for body in ('j:=w.spawn(b,bump); y:=w.join(j); delete(y); delete(a)',
                     'j:=w.spawn(a,bump); y:=w.join(j); _=b[1]; delete(y)',
                     'j:=w.spawn(a,bump); _=j',
                     'j:=w.spawn(a,bump); y:=w.join(j); _=y',
                     'j:=w.write(a,bump); t:=j; w.wait(j); w.wait(t); delete(a)',
                     'j:=w.write(a,bump); if a[0]==1 {w.wait(j)}; delete(a)',
                     'j:=w.read(a,peek); defer w.wait(j); delete(a)',
                     'defer delete(a); j:=w.write(a,bump); _=j'):
            self.reject(DATA+body,READ+'\n'+BUMP)

    def test_checks_worker_bodies_transitively(self):
        for helper in ('change :: proc(x:[]int){delete(x)}',
                       'state:int\nchange :: proc(x:[]int){state+=x[0]}',
                       'global:[]int\nchange :: proc(x:[]int){global=x}',
                       'change :: proc(x:[]int){release(x)}\nrelease :: proc(y:[]int){delete(y)}',
                       'import "thor:shared"\nchange :: proc(x:[]int){c:=shared.create(x[0]);shared.release(c)}'):
            self.reject(DATA+'j:=w.write(a,change);w.wait(j);delete(a)',helper)
        self.reject(DATA+'j:=w.read(a,nil);w.wait(j);delete(a)')
        self.reject(DATA+'op:=w.spawn; j:=op(a,bump); y:=w.join(j); delete(y)',BUMP)
        self.reject('x:=w.cell(1);j:=w.start_cell(x,f);w.wait(j);w.release(x)',
                    'f :: proc(c:w.Cell){w.release(c)}')
        self.reject('x:=w.cell(1);j:=w.start_cell(x,f);w.wait(j);w.release(x)',
                    'f :: proc(c:w.Cell){defer w.release(c)}')

    def test_guard_weak_and_atomic_obligations(self):
        for body in ('c:=w.cell(1); g:=w.lock(c); r:=g; w.unlock(g); w.set(r,3); w.release(c)',
                     'c:=w.cell(1); g:=w.lock(c); _=w.get(g); w.release(c)',
                     'c:=w.cell(1); v:=c; w.release(v); w.release(c)',
                     'c:=w.cell(1); v:=w.downgrade(c);w.release(v);a:=w.upgrade(v);w.release(a);w.release(c)',
                     'c:=w.cell(1); v:=w.retain(c);_=v; w.release(c)',
                     'c:=w.counter(1); v:=c; w.release(v); w.add(c,1)',
                     'c:=w.counter(1); if w.load(c)>0 { w.release(c) }'):
            self.reject(body)

    def test_channel_protocol(self):
        for body in ('w.send(ch,a)', 'j:=w.listen(ch,bump); y:=w.join(j); delete(y)',
                     'j:=w.listen(ch,bump); w.send(ch,b); y:=w.join(j);delete(y)',
                     'j:=w.listen(ch,bump); if a[0]>0 {w.send(ch,a)}; y:=w.join(j);delete(y)',
                     'j:=w.listen(ch,bump); w.send(ch,a);_=b[0]; y:=w.join(j);delete(y)',
                     'j:=w.listen(ch,bump);w.send(ch,a);w.send(ch,a);y:=w.join(j);delete(y)',
                     'j:=w.listen(ch,bump); k:=w.listen(ch,bump); w.send(ch,a);_=j;_=k',
                     'j:=w.listen(ch,bump); w.send(ch,a); _=j'):
            self.reject(DATA+'ch:=w.channel(); '+body,BUMP)

    def test_valid_ordering_and_independent_allocations(self):
        for body in ('defer delete(a); j:=w.write(b,bump); defer w.wait(j)',
                     'j:=w.write(a,bump); other:=make([]int,3); bump(other); delete(other); w.wait(j); delete(a)',
                     'j:=w.write(b,bump); alias:=j; w.wait(alias); bump(a); delete(a)',
                     'j:=w.write(a,bump); if 1<2 {w.wait(j)} else {w.wait(j)}; delete(a)'):
            with self.subTest(body=body):
                text=program(DATA+body,BUMP)
                self.verify(text,command='run')
                self.clean(text)

    def test_bounded_borrows_and_join_order(self):
        # Independent oracle. A parent read needs no outstanding writers.
        # A parent write needs all loans back. Submitting a second writer
        # also conflicts with every remaining reader on the same root.
        for first, second, same, joined, write in itertools.product(
                ('read', 'write'), ('read', 'write'), (False,True), ('none','x','y','xy','yx'), (False,True)):
            with self.subTest(first=first,second=second,same=same,joined=joined,write=write):
                text='a:=make([]int,4); b:=make([]int,4); alias:=a[:]; '
                for name, mode, arg in [('x',first,'a'), ('y',second,'alias' if same else 'b')]:
                    proc='bump' if mode=='write' else 'peek'
                    text+=f'{name}:=w.{mode}({arg},{proc}); '
                order='' if joined=='none' else joined
                for key in order:
                    text+=f'w.wait({key}); '
                text+='a[0]=2; ' if write else '_=a[0]; '
                for key in 'xy':
                    if key not in order:
                        text+=f'w.wait({key}); '
                source=program(text+'delete(a);delete(b)',BUMP+'\n'+READ)
                conflict=(same and 'write' in (first,second)
                          or 'x' not in order and (write or first=='write')
                          or same and 'y' not in order and (write or second=='write'))
                self.verify(source,'contract:' if conflict else None)

    def test_scalar_specializations(self):
        for scalar in ('u16','i64','f32'):
            for pair in pairs.PARALLEL:
                if pair.name not in ('message transfer','disjoint workers'):
                    continue
                with self.subTest(case=pair.name,scalar=scalar):
                    def typed(src):
                        return src.replace('[]int', '[]'+scalar).replace('channel()',f'channel({scalar})')
                    self.verify(typed(pair.thor),command='run')
                    self.clean(typed(pair.thor))
                    self.verify(typed(pair.invalid('thor')),'contract:')

    def test_documented_programs(self):
        guide=(base.ROOT/'runtime/workers/README.md').read_text(encoding='utf-8')
        examples=re.findall(r'```thor\n(.*?)```',guide,re.S)
        self.assertEqual(len(examples),6)
        for text in examples:
            with self.subTest(text=text):
                self.clean(text)
                self.verify(text,command='run')

    def test_runtime_checked_and_unchecked(self):
        self.clean(STRESS)
        for flags in ([], ['-disable-assert'],base.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(STRESS,command='run',flags=flags)
                self.verify(pairs.PARALLEL[0].invalid('thor'),'contract:',command='build',flags=flags)

    @unittest.skipUnless(shutil.which('odin'), 'native fallback needs Odin')
    def test_thread_creation_failure(self):
        # Replace just the two thread factory results in a disposable native
        # package. No fault injection hook is shipped in the library.
        package=self.root/'native'/'workers'
        shutil.copytree(base.ROOT/'runtime/workers',package)
        for dep in ("graph","typeinfo","worker_copy"):
            shutil.copytree(base.ROOT/"runtime"/dep,package.parent/dep,ignore=shutil.ignore_patterns("*_test.odin"))
        for name,callee in [('jobs.odin','entry'),('channel.odin','receive')]:
            file=package/name
            text=file.read_text()
            marker='thread.create('+callee+')'
            self.assertEqual(text.count(marker),1)
            file.write_text(text.replace(marker,'(^thread.Thread)(nil)'))
        source=self.root/'native.odin'
        from tests.test_worker_composition import SCORE, COPIES, RING
        for code,flags in itertools.product((STRESS,SCORE,COPIES,RING), ([],base.UNCHECKED)):
            source.write_text(code)
            run=subprocess.run(['odin','run',source,'-file',f'-collection:thor={package.parent}',
                                f'-out:{self.root / ("native-test.exe" if os.name=="nt" else "native-test")}',
                                *flags],text=True,capture_output=True,timeout=40)
            self.assertEqual(run.returncode,0,run.stderr)
