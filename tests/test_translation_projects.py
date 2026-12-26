"""Core 8.11. Compare declarative package rules, generated tables and native imports."""
import itertools
import json
import os
import subprocess
import unittest

from tests import test_rust_compiler as base
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel


def flag(b):
    return 'true' if b else 'false'


def cases():
    yield 'open ProjectTests ThorProjectConfig ThorProjectChoice ThorProjectGraph ThorProjectPaths'
    yield 'set_option maxHeartbeats 4000000'

    def eq(expr, answer):
        return f'example : {expr} = {answer} := by decide +kernel'

    # BFS, marking the seed only when reached by an actual edge, distinguishes
    # membership from a cycle back to the seed. Include unreachable cycles.
    dirs = ['["a"]', '["b"]', '["c"]']
    for mask in range(512):
        adj = [[j for j in range(3) if mask & (1 << (i*3 + j))] for i in range(3)]
        rows = [f'({d},[{",".join(dirs[j] for j in neighbors)}])'
                for d, neighbors in zip(dirs, adj)]
        seen = set()
        todo = adj[0].copy()
        while todo:
            node = todo.pop()
            if node not in seen:
                seen.add(node)
                todo.extend(adj[node])
        expect = [i == 0 or i in seen for i in range(3)] + [0 in seen]
        yield eq('(let g : Graph := [' + ','.join(rows) + ']; '
                 'let ds := closure g ["a"]; '
                 '[ds.contains ["a"],ds.contains ["b"],ds.contains ["c"],cyclic g ["a"]])',
                 '[' + ','.join(map(flag, expect)) + ']')

    # Each line is required. Groups are alternatives. Negative words
    # override a positive on that axis. Project group words are conjunctive.
    for system, arch, name, test, mode, hidden in itertools.product(
            ['linux', 'darwin', 'windows'], ['amd64', 'arm64', 'i386'],
            ['app', 'dev', 'other'], [False, True], [False, True], [False, True]):
        c = f'⟨"{system}","{arch}","{name}",{flag(test)},[]⟩'
        h = ('{lines := [[{os := {allow := ["darwin","windows"], deny := ["windows"]}},'
             '{os := {allow := ["linux"]},arch := {allow := ["amd64"]}}],'
             '[{arch := {deny := ["i386"]}}]],'
             'projects := [[(true,"app"),(false,"dev")],[(true,"dev")]]}')
        enabled = (system == 'darwin' or system == 'linux' and arch == 'amd64')
        filename = ('{last := .arch "amd64",prev := .os "linux",'
                    f'directoryMode := {flag(mode)}, hidden := {flag(hidden)}}}')
        yield eq(f'[select {c} {h},select {c} {filename},select {c} {{testOnly := true}}]',
                 '[' + ','.join(map(flag, (
                     enabled and arch != 'i386' and name in ('app', 'dev'),
                     not mode or (not hidden and system == 'linux' and arch == 'amd64'), test))) + ']')

    # Resolve relative and collection paths independently, including attempts
    # to ascend beyond the snapshot root and a part following an ascent.
    for collection, length in itertools.product([True, False], range(5)):
        for parts in itertools.product(['.', '..', 'x'], repeat=length):
            path = ['src', 'root'] if collection else ['app']
            for component in parts:
                if component == '..':
                    if not path:
                        path = None
                        break
                    path.pop()
                elif component != '.':
                    path.append(component)
            steps = {'.': '.here', '..': '.up', 'x': '.down "x"'}
            src = 'some "sdk"' if collection else 'none'
            yield eq(f'resolve root app ⟨{src},[{",".join(steps[t] for t in parts)}]⟩',
                     'none' if path is None else 'some ' + json.dumps(path))

    for first, second, last in itertools.product([False, True], repeat=3):
        c = ('{cfg with defines := [("x",.flag ' + flag(first)
             + '),("x",.flag ' + flag(second) + ')]}')
        yield eq(f'scan {c} (flatten (marked (.literal {flag(last)})))',
                 'some [0,' + str(1 if last else 4 if second else 5) + ']')

    for vis, active, kind, alias in itertools.product(
            ['world', 'packageOnly', 'fileOnly'], [False, True],
            ['.qualified', '.names ["x"]', '.names ["z"]', '.wildcard'],
            [None, '_', 'custom']):
        if kind == '.wildcard' and alias is not None:
            continue  # rejected by the edge parser, tested above
        visible = vis == 'world'
        live = visible and active
        wanted = kind == '.names ["x"]'
        reserve = wanted or kind == '.wildcard' and visible
        expected = [not kind.startswith('.names') or wanted and live, reserve,
                    reserve and live, alias is None and live, alias == 'custom' and live, False]
        arg = 'none' if alias is None else '(some ' + json.dumps(alias) + ')'
        yield eq(f'ports .{vis} {flag(active)} ({kind}) {arg}',
                 '[' + ','.join(map(flag, expected)) + ']')


class Kernel(unittest.TestCase):
    def test_cumulative_projects(self):
        main = base.ROOT/'tests/translation_projects.lean'
        with kernel(tuple(modules('ThorProjectProgram'))) as (lean, script):
            script.write_text('\n'.join([main.read_text(encoding='utf8'), *cases()])+'\n',
                              encoding='utf8')
            lean(str(script))



class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    compare = base.RustCompilerTests.compare
    invoke = base.RustCompilerTests.invoke

    def exercise(self, imports, body, files, expected, *, decls='', options=()):
        code = ('package main\nimport "core:fmt"\n' + imports + '\n' + decls
                + '\nmain :: proc() {\n' + body + '\n}\n')
        for flags in MODES:
            with self.subTest(flags=flags):
                self.compare(code, files=files, directory=True, flags=[*options, *flags],
                             expected=expected)

    def test_attribute_payload_is_not_privacy(self):
        self.exercise('import * "lib"', 'counter += 2; fmt.println(counter, lib.counter)',
                      {'lib/c.thor': '''package lib
@(link_name="private_number")
counter: int = 40
'''}, '42 42')

    def test_attribute_comment_is_not_privacy(self):
        self.exercise('import * "lib"', 'fmt.println(read_value())',
                      {'lib/m.thor': '''package lib
@(require_results /* private is only a comment */)
read_value :: proc() -> int { return 42 }
'''}, '42')

    def test_live_selection_and_builtin_shadow(self):
        self.exercise('import api "lib" / n, next',
                      'n += 1; p := &n; p^ += 2; next(); fmt.println(n, api.n, type_of)',
                      {'lib/api.thor': 'package lib\nn: int = 3\nnext :: proc() { n += 1 }\n'},
                      '7 7 false', decls='type_of :: false')

    def test_blank_selective_globals_and_overloads(self):
        self.exercise('import _ "lib" / state, g, T, K',
                      'v := T{K}; state += g(v.n); fmt.println(state, g(f64(1)))',
                      {'lib/api.odin': '''package lib
state: int
T :: struct { n: int }
K :: 9
i :: proc(a: int) -> int { return a+1 }
f :: proc(a: f64) -> int { return int(a)+2 }
g :: proc{i,f}
'''}, '10 3')

    def test_selecting_sdk_storage_without_wildcards_or_type_queries(self):
        self.exercise('import "core:os" / stdout',
                      'fmt.println(&stdout == &os.stdout)', {}, 'true')

    def test_private_declaration_cannot_capture_public_callback(self):
        self.exercise('import * "first"\nimport * "second"',
                      'fmt.println(selected, apply(5))',
                      {'first/api.thor': '''package first
@private
apply :: fn(x: int) -> int { x + 101 }
''', 'second/api.thor': 'package second\napply :: fn(x: int) -> int { x + 3 }\n'},
                      '7 8', decls='selected :: #run apply(4)')

    def test_config_changes_validation_and_reuses_only_matching_facts(self):
        files = {'lib/v.thor': '''package lib
when #config(CONST, false) { value :: 19 } else { value: int = 7 }
'''}
        for option, expected in (('false', '7'), ('true', '19'), ('false', '7')):
            self.exercise('import _ "lib" / value', 'fmt.println(value)', files,
                          expected, options=['-define:CONST='+option])

    def test_diamond_and_paths_preserve_a_single_global(self):
        self.exercise('import "left"\nimport "right"\nimport _ "shared" / n',
                      'left.bump(); right.bump(); fmt.println(n)',
                      {'left/lib.thor': '''package left
import _ "../shared" / n
bump :: proc() { n += 1 }
''', 'right/lib.thor': '''package right
import * "../shared/."
bump :: proc() { n += 2 }
''', 'shared/lib.thor': 'package shared\nn: int = 8\n'}, '11')

    def test_unreachable_and_excluded_files_contribute_no_edges(self):
        dead = 'package main\nimport "does_not_exist"\n'
        self.exercise('import * "lib"', 'fmt.println(chosen)', {
            'ignored.thor': '#+ignore\n'+dead,
            'onlytest.thor': '#+test\n'+dead,
            'other.thor': '#+build-project-name elsewhere\n'+dead,
            'dead/u.thor': dead,
            'lib/lib.thor': '#+build-project-name other, input !other\npackage lib\nchosen :: 42\n'
        }, '42')

    def test_collection_retarget_changes_transitive_compile_time_result(self):
        for dest, expected in (('one', '3'), ('two', '8'), ('one', '3')):
            files = {'front/a.thor': '''package front
import _ "pkg:back" / add
calc :: fn(x: int) -> int { add(x) }
'''}
            for name, amount in [('one', 1), ('two', 6)]:
                files[f'{name}/back/lib.thor'] = ('package back\n'
                    f'add :: fn(x: int) -> int {{ x + {amount} }}\n')
            self.exercise('import "front" / calc', 'fmt.println(y, calc(2))', files,
                          expected+' '+expected, decls='y :: #run calc(2)',
                          options=['-collection:pkg='+str(self.app/dest)])

    def test_file_private_shadow_and_package_override(self):
        self.exercise('import "lib"', 'fmt.println(lib.one(), lib.two())',
                      {'lib/a.thor': '''#+private file
package lib
hidden :: 11
@private
package_value :: proc() -> int { return hidden }
''', 'lib/b.thor': '''package lib
@(private="file") hidden :: 12
one :: proc() -> int { return package_value() }
two :: proc() -> int { return hidden }
'''}, '11 12')

    def test_inactive_names_are_reserved_but_not_materialized(self):
        files = {'lib/a.thor': 'package lib\nwhen false { maybe :: 9 } else { active :: 3 }\n'}
        self.exercise('import * "lib"', 'fmt.println(active)', files, '3')
        self.compare('package main\nimport * "lib"\nmaybe :: 6\nmain :: proc(){}\n',
                     files=files, command='check', directory=True,
                     fail='declaration conflicts with wildcard import: maybe')

    def test_selection_errors_keep_the_original_import_site(self):
        for lib in ('@private\nsecret: int', '@(private="file")\nsecret: int',
                    'when false { secret: int }', 'different: int'):
            with self.subTest(lib=lib):
                r = self.compare('package main\nimport _ "lib" / secret\nmain :: proc() {}\n',
                                 files={'lib/lib.thor': 'package lib\n'+lib+'\n'},
                                 directory=True, command='check', fail='secret')
                self.assertIn('main.thor(2:18)', r.stderr)

    def test_names_never_reexport_or_escape_their_file(self):
        for use in ('inner', 'wrap.inner'):
            with self.subTest(use=use):
                self.compare('package main\nimport "wrap"\nmain :: proc(){_='+use+'}\n',
                             files={'wrap/w.thor': 'package wrap\nimport * "../lib"\n',
                                    'lib/l.thor': 'package lib\ninner :: 1\n',
                                    'sibling.thor': 'package main\nimport * "lib"\n'},
                             directory=True, command='check', fail='inner')

    def test_broken_dependency_is_checked_only_after_selection(self):
        self.compare('package main\nimport "lib"\nmain :: proc(){}\n',
                     files={'lib/a.thor': 'package lib\nimport "missing"\n'},
                     directory=True, command='check', fail='imported package does not exist')


    def test_native_equivalence_and_emission_across_provider_changes(self):
        # A source edit can change storage *kind* while every importing
        # file stays byte-identical. Compare the entire emitted source set.
        ref = self.root/'reference'
        (ref/'lib').mkdir(parents=True)
        (self.app/'lib').mkdir()
        source = ('package main\nimport "core:fmt"\nimport api "lib"\n'
                  'main :: proc() { fmt.println(api.value, api.read()) }\n')
        (ref/'main.odin').write_text(source, encoding='utf8')
        self.source.write_text(source.replace('"lib"', '"lib" / value, read')
                               .replace('api.value, api.read()', 'value, read()'), encoding='utf8')

        def emitted(flags):
            dst = self.root/'rust'
            for file in dst.rglob('*.odin'):
                file.unlink()
            run = self.invoke('rust', 'transpile', flags=flags, directory=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            files = {f.relative_to(dst): f.read_bytes() for f in dst.rglob('*.odin')}
            self.assertTrue(any(p.name == 'main.odin' for p in files))
            self.assertTrue(any(p.name == 'data.odin' for p in files))
            return files

        for decl, expected in [('value :: 4', '4 5'), ('value: int = 9', '9 10')]:
            lib = 'package lib\n' + decl + '\nread :: proc() -> int { return value+1 }\n'
            (ref/'lib/data.odin').write_text(lib, encoding='utf8')
            (self.app/'lib/data.thor').write_text(lib, encoding='utf8')
            for flags in MODES:
                with self.subTest(flags=flags, decl=decl):
                    oracle = subprocess.run(
                        [os.environ.get('THOR_ODIN', 'odin'), 'run', str(ref),
                         '-thread-count:1', *flags], cwd=self.root, text=True,
                        capture_output=True, timeout=90)
                    self.assertEqual(oracle.returncode, 0, oracle.stderr)
                    self.assertEqual(oracle.stdout.strip(), expected)
                    run = self.invoke('rust', 'run', flags=flags, directory=True)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, oracle.stdout)
                    warm = emitted(flags)
                    cold = emitted([*flags, '--no-cache'])
                    self.assertEqual(warm, cold)

