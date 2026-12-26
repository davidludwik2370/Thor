"""Discover from disk and independently replay package and nested call facts."""
import copy
from contextlib import ExitStack
import json
from pathlib import Path
import subprocess
import unittest

from tests import test_rust_compiler as base
from tests import test_translation_dispatch as dispatch
from tests import test_translation_frontend as front
from tools.check_vet_source import kernel


def string(s):
    return json.dumps(s, ensure_ascii=False)


def entries(snapshot):
    return dispatch.seq(f'⟨{string(Path(name).parent.as_posix())},{string(Path(name).name)},'
                        f'{list(raw.encode())}⟩' for name, raw in snapshot.items())


def report(result):
    rows, calls = result
    paths = dispatch.seq(f'({string(p)},{str(active).lower()})' for p, active in rows)
    return f'({paths},{dispatch.seq(map(dispatch.observation, calls))})'


HEADER = """import ThorFrontGraph
open ThorFrontGraph ThorFrontDiscovery ThorFrontFiles
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
"""


class Graph(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        front.Frontend.setUpClass.__func__(cls)
        resources = ExitStack()
        cls.addClassCleanup(resources.close)
        cls.proof = resources.enter_context(kernel(front.modules('ThorFrontGraph')))

    def prove(self, script):
        lean, path = self.proof
        path.write_text(HEADER + script)
        lean(str(path))

    def replay(self, disk, *, overlay=None, collections=None, flags=(), target='darwin_arm64',
               mutations=(), testing=False):
        overlay = overlay or {}
        collections = collections or {}
        for name, raw in disk.items():
            file = self.root/name
            file.parent.mkdir(exist_ok=True, parents=True)
            file.write_bytes(raw.encode())
        options = ['-target:'+target]
        if testing:
            options.append('-build-mode:test')
        options.extend(f'-collection:{k}={self.root/v}' for k, v in collections.items())
        options.extend(f'-define:{key}={str(b).lower()}' for key, b in flags)
        request = self.root/'request.json'
        request.write_text(json.dumps([str(self.root), str(self.app), str(self.root/'cache'),
                                       options, {str(self.root/k): v for k, v in overlay.items()}]))
        runs = json.loads(subprocess.check_output([self.observer, '--project', request], timeout=90))
        self.assertEqual(len(runs), 2)
        self.assertEqual(runs[0], runs[1])
        paths, rounds = runs[0]
        self.assertEqual(len(rounds), 2)
        self.assertEqual(rounds[0], rounds[1])
        result = paths, rounds[0]
        os_name, arch = target.split('_')
        roots = dispatch.seq(f'({string(k)},{string(v)})' for k, v in collections.items())
        settings = dispatch.seq(f'({string(k)},{str(b).lower()})' for k, b in flags)
        entry = string(self.app.relative_to(self.root).as_posix())
        checks = [
            f'def img : Image := ⟨{entries(disk)},{entries(overlay)},{roots},'
            f'{string(os_name)},{string(arch)},{str(testing).lower()}⟩',
            f'def flags : Flags := {settings}',
            f'def result : Report := {report(result)}',
            f'example : accepts img {entry} flags result = true := by decide +kernel',
        ]
        for change in mutations:
            another = copy.deepcopy(result)
            change(*another)
            self.assertNotEqual(result, another)
            checks.append(f'#guard !accepts img {entry} flags {report(another)}')
        self.prove('\n'.join(checks)+'\n')
        return result

    def test_nested_cross_package(self):
        disk = {'input/util/x.thor': '''package utils
identity :: proc(x:$T)->T{return x}
''', 'input/main.thor': '''package main
import "util/"
pick :: proc(x: $T) -> T {return x}
probe :: proc(n:int, f:f64) {
    _ = pick(util.identity(util.identity(n)))
    _ = util.identity(pick(f))
}
main :: proc(){}
'''}
        paths, calls = self.replay(disk, mutations=[
            lambda p, c: p.reverse(),
            lambda p, c: c.pop(1),
            lambda p, c: c[0][2][0][2][0][0].__setitem__(1, c[2][0][1]),
            lambda p, c: c[2].__setitem__(3, 'f64'),
            lambda p, c: c[1][2][0][1][0].__setitem__(1, 'bool'),
        ])
        self.assertEqual(paths, [['input/main.thor', True], ['input/util/x.thor', True]])
        self.assertEqual([r[3] for r in calls], ['int']*3+['f64']*2)

    def test_diamond_tags_and_unreachable_sources(self):
        disk = {
            'input/z_test.thor': 'package main\n',
            'input/main.thor': '''package main
import a "left"
import b "right"
probe :: proc(n: int) { _ = a.ident(b.ident(n)) }
main :: proc(){}
''',
            'input/right/r.thor': '''package other
import s "../shared"
ident :: proc(x:$T) -> T {return x}
test_b :: proc(n:int){ _ = s.keep(n) }
''',
            'input/left/l.thor': '''package other
import "../shared/."
ident :: proc(x:$T) -> T {return x}
test_a :: proc(n:int){ _ = shared.keep(n) }
''',
            'input/shared/x.odin': 'package tools\nkeep :: proc(x:int) -> int {return x}\n',
            'input/unused/u.thor': 'invalid text',
            'input/s.txt': 'not a source',
            'input/off.thor': '#+ignore\npackage main\nimport "missing"\n',
            'input/x_linux.thor': 'package main\nimport "missing"\n',
            'input/x.thor': '#+build darwin arm64\npackage main\n',
            'input/.hidden.thor': 'package main\nimport "missing"\n',
        }
        paths, calls = self.replay(disk, mutations=[
            lambda p, c: p.append(['input/unused/u.thor', True]),
            lambda p, c: p.append(p[-2]),
            lambda p, c: p[0].__setitem__(1, True),
            lambda p, c: c[1][1].__setitem__(0, c[0][1][0]),
        ])
        self.assertEqual([name for name, active in paths if active], [
            'input/main.thor','input/x.thor','input/z_test.thor','input/left/l.thor',
            'input/shared/x.odin','input/right/r.thor'])
        self.assertEqual(calls[-2][1], calls[-1][1])
        self.assertNotEqual(calls[0][1], calls[1][1])

    def test_selected_import_and_local_precedence(self):
        disk = {
            'input/main.thor': '''package main
import "lib/." / ident, action
import * "more"
when #config(ALT, false) {
    action :: proc(x: int) -> int {return x}
}
probe :: proc(n:int) {
    _ = action(ident(more.keep(n)))
    _ = keep(lib.ident(n))
}
main :: proc(){}
''',
            'input/lib/a.thor': '''package lib
ident :: proc(x:$T) -> T {return x}
action :: proc(x:int) -> bool {return true}
''',
            'input/more/a.thor': 'package more\nkeep :: proc(x:int) -> int {return x}\n',
        }
        for enabled in (False, True, False):
            _, calls = self.replay(disk, flags=[('ALT', enabled)])
            self.assertEqual(calls[0][3], 'int' if enabled else 'bool')
            self.assertEqual(calls[0][1][0], 0 if enabled else 1)

    def test_overlay_and_collection(self):
        disk = {
            'input/main.thor': '''package main
import "set:util"
probe :: proc(n: int) { _ = util.pick(n) }
main :: proc(){}
''',
            'library/util/x.thor': 'package util\npick :: proc(x: int) -> bool {return true}\n',
        }
        edit = {'library/util/x.thor':'package util\n',
                'library/util/next.thor':'package util\npick :: proc(x:$T)->T{return x}\n'}
        for overlay in ({}, edit, {}):
            paths, calls = self.replay(disk, overlay=overlay, collections={'set': 'library'})
            self.assertEqual(calls[0][3], 'int' if overlay else 'bool')
            self.assertEqual(len(paths), 3 if overlay else 2)

    def test_nested_named_arguments_and_tied_results(self):
        disk = {'input/main.thor': '''package main
id :: proc(v: $T) -> T {return v}
pair :: proc(left: $A, right: $B) -> B {return right}
first :: proc(x: int) -> int {return x}
other :: proc(x: int) -> int {return x}
both :: proc{first, other}
probe :: proc(n:int, f:f64) {
    value := pair(right=id(f), left=id(n))
    _ = pair(id(value), both(id(n)))
    _ = pair(id(n), id(n))
}
main :: proc(){}
'''}
        _, calls = self.replay(disk, mutations=[
            lambda p, c: c[0][2][0][2].reverse(),
            lambda p, c: c[-2].__setitem__(0, c[-1][0]),
            lambda p, c: c[5][2].pop(),
        ])
        self.assertEqual([c[3] for c in calls], ['f64','f64','int','int','f64','int','int','int','int','int'])
        self.assertEqual(len(calls[5][2]), 2)
        self.assertEqual(calls[0][2][0][2], [[calls[2][0]], [calls[1][0]]])

    def test_active_import_changes_with_platform(self):
        disk = {
            'input/main.thor': 'package main\nmain :: proc() {}\n',
            'input/a_linux_amd64.thor': 'package main\nimport a "left"\nprobe :: proc(n:int){ _ = a.id(n) }\n',
            'input/b.thor': '#+build darwin\r\npackage main\r\nimport "right"\r\nprobe :: proc(n:int){ _ = right.id(n) }\r\n',
            'input/left/x.thor': 'package left\nid :: proc(x:int)->int{return x}\n',
            'input/right/x.thor': 'package right\nid :: proc(x:int)->bool{return true}\n',
        }
        for target in ('linux_amd64','darwin_arm64','linux_amd64'):
            paths, calls = self.replay(disk, target=target)
            self.assertEqual(len(paths), 4)
            package, result = ('left','int') if target.startswith('linux') else ('right','bool')
            self.assertEqual(paths[-1], ['input/'+package+'/x.thor', True])
            self.assertEqual([c[3] for c in calls], [result])

    def test_cycles_missing_and_duplicate_entries(self):
        disk = {
            'input/main.thor': 'package main\nimport "child"\nmain :: proc() {}\n',
            'input/child/other.thor': 'package child\nimport back ".."\n',
        }
        missing = {'input/main.thor': disk['input/main.thor']}
        self.prove(f'''def img : Image := ⟨{entries(disk)},[],[],"darwin","arm64",false⟩
def missing : Image := ⟨{entries(missing)},[],[],"darwin","arm64",false⟩
example : packages img "input" = some ["input","input/child"] := by decide +kernel
example : replay missing "input" [] = none := by decide +kernel
example : replay {{img with disk := img.disk ++ img.disk}} "input" [] = none := by decide +kernel
example : directory img "input" "../../outside" = none := by decide +kernel
example : directory img "input" "unknown:child" = none := by decide +kernel
''')

    def test_implicit_name_runtime_and_run(self):
        (self.app/'sub/other').mkdir(parents=True)
        lib = self.app/'sub/x.thor'
        lib.write_text('package mathlib\ntwice :: proc(x:int)->int {return x*2}\n')
        for spelling, name in [('"sub/"', 'sub'), ('"sub/."', 'sub'),
                               ('"sub/other/.."', 'sub'), ('lib "sub/."', 'lib')]:
            source = f'''package main
import {spelling}
import "core:fmt"
main :: proc() {{
    fmt.println({name}.twice({name}.twice(2)), #run {name}.twice({name}.twice(3)))
}}
'''
            self.source.write_text(source)
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(spelling=spelling, flags=flags):
                    result = self.invoke('rust', flags=flags, directory=True)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout.strip(), '8 12')
            vet = self.invoke('rust', 'vet', flags=['--apply'], directory=True)
            self.assertEqual(vet.returncode, 0, vet.stderr)
            self.assertEqual(self.source.read_text(), source)
        lib.write_text('package mathlib\ntwice :: proc(x:int)->int {return x*3}\n')
        result = self.invoke('rust', directory=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), '18 27')


    def test_return_chain_across_group_and_imports(self):
        disk = {
            'input/main.thor': '''package main
import _ "lib" / select_id
wrap :: proc(n:int) -> int {
    saved := select_id(n)
    return select_id(select_id(saved))
}
main :: proc() { wrap(2) }
''',
            'input/lib/resolve.thor': '''package lib
inner :: proc(i: int) -> int {return i}
fast :: proc(x: int) -> int {return inner(inner(x))}
slow :: proc(x: bool) -> bool {return x}
select_id :: proc{fast,slow}
'''}
        _, calls = self.replay(disk, mutations=[
            lambda p, c: c.clear(),
            lambda p, c: c.pop(2),
            lambda p, c: c.pop(-1),
            lambda p, c: c[1][2][0].__setitem__(0,c[4][2][0][0]),
        ])
        self.assertEqual([c[3] for c in calls], ['int']*6)
        self.assertEqual(calls[0][1], calls[2][1])
        self.assertEqual(calls[4][1], calls[5][1])

    def test_inconsistent_inner_result_cannot_be_discarded(self):
        src = '''package main
one :: proc(x:int)->int{return x}
two :: proc(x:int)->bool{return false}
choose :: proc{one,two}
test :: proc(x:int)->int{return one(choose(x))}
'''
        for raw in [src,src.replace('one(choose(x))','one(missing(x))'),
                    src.replace('one(choose(x))','x+one(x)')]:
            image = entries({'input/main.thor':raw})
            self.prove(f'''def img : Image := ⟨{image},[],[],"darwin","arm64",false⟩
example : replay img "input" [] = none := by decide +kernel
''')

    def test_test_mode_reaches_new_dependency(self):
        disk = {
            'input/main.thor': 'package main\nmain :: proc() {}\n',
            'input/checks.thor': '#+test\npackage main\nimport "extra"\ntry_it :: proc(x:int)->int{return extra.id(x)}\n',
            'input/extra/helper.thor': 'package extra\nid :: proc(x:int)->int{return x}\n',
        }
        for enabled in (False,True,False):
            paths, calls = self.replay(disk, testing=enabled)
            self.assertEqual(paths[0], ['input/checks.thor',enabled])
            self.assertEqual(len(paths), 3 if enabled else 2)
            self.assertEqual(len(calls), int(enabled))

    def test_parent_namespace_discovery(self):
        self.app = self.app/'cli'
        disk = {
            'input/cli/main.thor': '''package main
import ".."
probe :: proc(n:int)->int{return input.twice(input.twice(n))}
main :: proc(){}
''',
            'input/defs.thor': 'package helpers\ntwice :: proc(x:int)->int{return 2*x}\n',
        }
        paths, calls = self.replay(disk)
        self.assertEqual(paths, [['input/cli/main.thor',True],['input/defs.thor',True]])
        self.assertEqual([c[1][0] for c in calls], [1,1])
        self.assertEqual([c[3] for c in calls], ['int','int'])

    def test_collection_namespace_discovery(self):
        disk = {
            'input/main.thor': '''package main
import "set:."
probe :: proc(n:int)->int{return helpers.twice(helpers.twice(n))}
main :: proc(){}
''',
            'library/helpers/defs.thor': 'package utils\ntwice :: proc(x:int)->int{return 2*x}\n',
        }
        paths, calls = self.replay(disk, collections={'set':'library/helpers'})
        self.assertEqual(paths[1], ['library/helpers/defs.thor',True])
        self.assertEqual([c[1][0] for c in calls], [1,1])

    def test_parent_and_collection_runtime(self):
        lib = self.app/'defs.thor'
        lib.write_text('package helpers\ntwice :: proc(x:int)->int{return 2*x}\n')
        root = self.app
        self.app = root/'cli'
        self.app.mkdir()
        self.source = self.app/'main.thor'
        for path, flags in [('..', []), ('set:.', ['-collection:set='+str(root)])]:
            self.source.write_text(f'''package main
import "{path}"
import "core:fmt"
main :: proc() {{
    fmt.println(input.twice(input.twice(3)), #run input.twice(input.twice(4)))
}}
''')
            for mode in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(path=path, mode=mode):
                    result = self.invoke('rust', flags=flags+mode, directory=True)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout.strip(), '12 16')
