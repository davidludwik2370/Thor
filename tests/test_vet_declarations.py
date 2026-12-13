"""Compiler-validated edits for unused imports and declarations."""
from tests.test_rust_compiler import compiler_engines
import json
import os
import subprocess
import unittest

from tests import test_rust_compiler as native
from tests import test_unused_vet as usage


class VetDeclarationTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = usage.UnusedVetTests.setUp
    write = usage.UnusedVetTests.write
    invoke = usage.UnusedVetTests.invoke

    def reports(self, text, *flags, engines=None, **kwargs):
        reports = []
        for engine in engines or compiler_engines():
            self.write(text)
            with self.subTest(engine=engine):
                result, errors = self.invoke(engine, '--vet=unused', *flags, **kwargs)
                reports.append((errors, self.source.read_bytes()))
        self.assertEqual(len(reports),len(engines or compiler_engines()))
        for report in reports[1:]:
            self.assertEqual(report,reports[0])
        return reports[0]

    def test_unused_imports_and_types_have_distinct_codes_and_fixes(self):
        text = '''package main
import "base:builtin"
import unused "core:math"
Unused::struct{x:int}
Choice::enum{a,b}
main::proc(){Local::distinct int}
'''
        errors, unchanged = self.reports(text, engines=('rust',))
        self.assertEqual(unchanged, text.encode())
        self.assertEqual(sorted(error['code'] for error in errors),
                         ['thor/unused-import']*2+['thor/unused-type']*3)
        self.assertEqual({error['msgs'][0] for error in errors if error['code']=='thor/unused-type'},
                         {"Type 'Unused' declared but not used", "Type 'Choice' declared but not used", "Type 'Local' declared but not used"})
        for error in errors:
            self.assertEqual(error['type'], 'warning')
            self.assertEqual(error['fix']['text'], '' if error['code']=='thor/unused-import' else '@(unused) ')
        remaining, updated = self.reports(text, '--apply', engines=('rust',))
        self.assertNotIn(b'import ', updated)
        self.assertIn(b'@(unused) Unused::struct', updated)
        self.assertIn(b'@(unused) Local::distinct int', updated)
        self.assertEqual(remaining, [])

    def test_selective_and_wildcard_imports_are_removed_only_when_wholly_unused(self):
        (self.app/'leaf').mkdir()
        (self.app/'leaf/main.odin').write_text('package leaf\nA::1\nB::2\n')
        text = '''package main
import * "core:math"
import _ "leaf" / A, B
main::proc(){}
'''
        errors, updated = self.reports(text, '--apply')
        self.assertEqual(errors, [])
        self.assertNotIn(b'import', updated)
        used = '''package main
import "core:fmt" / print, println
import * "core:math"
main::proc(){print(sqrt(f64(4)))}
'''
        errors, updated = self.reports(used, '--apply')
        self.assertEqual(errors, [])
        self.assertEqual(updated, used.encode())

    def test_aliases_using_type_annotations_and_fstrings_count_as_uses(self):
        text = '''package main
import "thor:basic" / print
import "core:math"
import time "core:time"
Thing::struct{duration:time.Duration}
Alias::Thing
root::math.sqrt
main::proc(){
    using math
    value:Alias
    print(f"{root(f64(4))} {sin(f64(0))} {value.duration}")
}
'''
        errors, updated = self.reports(text, '--apply')
        self.assertEqual(errors, [])
        self.assertEqual(updated, text.encode())

    def test_shadowed_names_and_field_labels_do_not_keep_imports_alive(self):
        text = '''package main
import thread "base:builtin"
import _ "core:math" / sin
Record::struct{thread,sin:int}
main::proc(){
    thread,sin:=1,2
    item:=Record{thread=thread,sin=sin}
    _=item.thread
    _=item.sin
}
'''
        errors, updated = self.reports(text, '--apply')
        self.assertEqual(errors, [])
        self.assertNotIn(b'import ', updated)

    def test_imports_in_other_configurations_and_blank_imports_are_preserved(self):
        text = '''package main
import "core:fmt"
import _ "core:math"
main::proc(){when ODIN_DEBUG{fmt.println("debug")}}
'''
        for flags in ([], ['-debug']):
            errors, updated = self.reports(text, '--apply', *flags)
            self.assertEqual(errors, [])
            self.assertEqual(updated, text.encode())

    def test_sibling_packages_and_native_files_keep_referenced_types_alive(self):
        (self.app/'library').mkdir()
        (self.app/'library/main.thor').write_text('package library\nExported::struct{x:int}\n')
        (self.app/'native.odin').write_text('package main\nconsume::proc(value:NativeUsed){_=value}\n')
        text = '''package main
import "library"
NativeUsed::struct{x:int}
SiblingUsed::struct{x:int}
main::proc(){value:library.Exported;_=value;consume({1});other()}
'''
        (self.app/'sibling.thor').write_text('package main\nother::proc(){value:SiblingUsed;_=value}\n')
        errors, updated = self.reports(text, '--apply')
        self.assertEqual(errors, [])
        self.assertEqual(updated, text.encode())

    def test_recursive_types_need_an_external_use_and_type_shapes_are_recognized(self):
        text = '''package main
Node::struct{next:^Node}
Callback::proc(int)->int
Numbers::[]int
Number::distinct int
Choice::union{int,string}
Generic::struct($T:typeid){value:T}
Used::struct{next:^Used}
Alias::Used
main::proc(){value:Alias;_=value}
'''
        errors, updated = self.reports(text, '--apply', engines=('rust',))
        self.assertEqual([error['msgs'][0].split("'")[1] for error in errors], ['Node'])
        self.assertTrue(all(error['code']=='thor/unused-type' and 'fix' not in error for error in errors))
        expected = text
        for name in ('Callback', 'Numbers', 'Number', 'Choice', 'Generic'):
            expected = expected.replace(name+'::', '@(unused) '+name+'::')
        self.assertEqual(updated, expected.encode())

    def test_hilo_type_and_procedure_apply_together_and_stay_clean(self):
        text = '''package main
Strategy :: enum { high, low }
Board :: [4]int
@(private="file")
print_board :: proc(board: Board) { _ = board }
main :: proc() {}
'''
        self.write(text)
        _, warnings = self.invoke('rust')
        self.assertEqual([row['code'] for row in warnings], ['thor/unused-type', 'thor/unused-procedure'])
        expected = text.replace('Strategy ::', '@(unused) Strategy ::').replace('@(private', '@(unused) @(private')
        for flags in (['--apply'], [], ['--apply']):
            _, warnings = self.invoke('rust', *flags)
            self.assertEqual(warnings, [])
            self.assertEqual(self.source.read_text(), expected)
        for name, use in [('Strategy', '_ = Strategy.high'), ('print_board', 'print_board({})')]:
            self.write(expected.replace('main :: proc() {}', 'main :: proc() {'+use+'}'))
            _, errors = self.invoke('rust', command='check', status=1)
            self.assertEqual(errors[0]['code'], 'thor/unused-reference')
            self.assertIn(name, errors[0]['msgs'][0])

    def test_sibling_configuration_and_excluded_file_protect_package_declarations(self):
        text = ('package main\nStrategy::enum{a}\nprint_board::proc(){}\n'
                'TestOnly::distinct int\nSpare::distinct int\nmain::proc(){work()}\n')
        (self.app/'sibling.thor').write_text('package main\nwork::proc(){when #config(EXTRA,false){_=Strategy.a;print_board()}}\n')
        (self.app/'extra.thor').write_text('#+test\npackage main\ncheck_test::proc(){_=TestOnly(1)}\n')
        errors, updated = self.reports(text,'--apply', engines=('rust',))
        self.assertEqual(updated, text.replace('Spare::', '@(unused) Spare::').encode())
        self.assertEqual({row['msgs'][0].split("'")[1] for row in errors}, {'Strategy','print_board','TestOnly'})
        self.assertTrue(all('fix' not in row for row in errors))
        self.invoke('rust', '-define:EXTRA=true', command='check')

    def test_partial_package_and_library_api_are_protected(self):
        text = ('package main\nStrategy::enum{a}\nprint_board::proc(){}\n'
                '@(private="file") hidden::proc(){}\nmain::proc(){}\n')
        (self.app/'sibling.thor').write_text('package main\nclient::proc(){_=Strategy.a;print_board()}\n')
        self.write(text)
        result = subprocess.run([str(native.RUST),'vet',str(self.source),'--vet=unused','--apply','-json-errors',
                                 '--output-dir',str(self.output)],cwd=self.root,capture_output=True,text=True,timeout=90)
        self.assertEqual(result.returncode,0,result.stderr)
        self.assertEqual(self.source.read_text(),text.replace('@(private=', '@(unused) @(private='))
        (self.app/'sibling.thor').unlink()
        library = self.app/'library'
        library.mkdir()
        library_text = text.replace('package main', 'package library').replace('main::proc(){}','VALUE::1')
        (library/'library.thor').write_text(library_text)
        self.write('package main\nimport "library"\nmain::proc(){_=library.VALUE}\n')
        _, errors = self.invoke('rust','--vet=unused','--apply')
        self.assertEqual({row['msgs'][0].split("'")[1] for row in errors}, {'Strategy','print_board'})
        self.assertEqual((library/'library.thor').read_text(),library_text.replace('@(private=', '@(unused) @(private='))

    def test_native_type_aliases_are_distinguished_from_native_value_and_proc_aliases(self):
        for imports, alias, value in [('import "core:time" / Duration, Second','Duration','Second'),
                                      ('import "core:time"','time.Duration','time.Second')]:
            text = ('package main\n'+imports+'\nimport "core:fmt"\n'
                    'Unused::'+alias+'\nDelay::'+value+'\nPrint::fmt.println\nmain::proc(){_=Print}\n')
            errors, updated = self.reports(text,'--apply', engines=('rust',))
            self.assertEqual(errors, [])
            self.assertEqual(updated, text.replace('Unused::', '@(unused) Unused::').encode())

    def test_instantiated_generic_type_aliases_are_unused_types(self):
        text = 'package main\nBox::struct($T:typeid){value:T}\nUnused::Box(int)\nmain::proc(){}\n'
        errors, updated = self.reports(text,'--apply', engines=('rust',))
        self.assertEqual(errors, [])
        self.assertEqual(updated, text.replace('Unused::', '@(unused) Unused::').encode())

    def test_removal_preserves_comments_crlf_neighbors_and_updates_warning_ranges(self):
        text = ('// 😀\r\npackage main\r\n'
                'import "base:builtin"; import "core:fmt" // keep comment\r\n'
                'import _ "core:math" / /* middle */ sin,\r\n cos // tail\r\n'
                'Unused::struct{next:^Unused}\r\nmain::proc(){fmt.println("ready")}\r\n')
        errors, updated = self.reports(text, '--apply')
        self.assertEqual(len(errors), 1, errors)
        self.assertEqual(errors[0]['code'], 'thor/unused-type')
        self.assertIn(b'import "core:fmt" // keep comment\r\n', updated)
        self.assertIn(b'/* middle */', updated)
        self.assertIn(b'// tail\r\n', updated)
        self.assertNotIn(b'\n', updated.replace(b'\r\n', b''))
        self.assertEqual(errors[0]['pos']['offset'], updated.index(b'Unused'))
        self.assertEqual(errors[0]['pos']['line'], updated[:updated.index(b'Unused')].count(b'\n')+1)

    def test_multiline_line_comments_never_swallow_neighboring_imports(self):
        text = ('package main\nimport _ "core:math" / sin, // keep middle\n'
                'cos; import "core:fmt"\nmain::proc(){fmt.println("ready")}\n')
        errors, updated = self.reports(text, '--apply')
        self.assertEqual(errors, [])
        self.assertIn(b'// keep middle\n', updated)
        self.assertIn(b'import "core:fmt"', updated)
        self.assertNotIn(b'import _', updated)

    def test_type_tags_and_import_removal_respect_the_ask_answer(self):
        text = 'package main\nUnused::struct{x:int}\nmain::proc(){}\n'
        for engine in compiler_engines():
            self.write(text)
            result, errors = self.invoke(engine, '--vet=unused', '--ask', input='y\n')
            self.assertEqual('[y/N]' in result.stdout, engine == 'rust')
            self.assertEqual(self.source.read_text(), text.replace('Unused::','@(unused) Unused::') if engine == 'rust' else text)
            self.assertEqual([error['code'] for error in errors], [] if engine == 'rust' else ['thor/unused-type'])
            imported = text.replace('Unused::', 'import "base:builtin"\nUnused::')
            for answer in ('n\n','y\n'):
                self.write(imported)
                result, errors = self.invoke(engine, '--vet=unused', '--ask', input=answer)
                self.assertIn('[y/N]', result.stdout)
                self.assertEqual('import ' in self.source.read_text(), answer=='n\n')

    def test_warning_policy_and_opt_in_behavior_match_other_vet_rules(self):
        text = 'package main\nimport "base:builtin"\nUnused::struct{x:int}\nmain::proc(){}\n'
        for engine in compiler_engines():
            self.write(text)
            _, errors = self.invoke(engine, command='check')
            self.assertEqual(errors, [])
            for command, flags, status in [('vet',['--vet=unused','-ignore-warnings'],0),
                                           ('vet',['--vet=unused','-warnings-as-errors'],1),
                                           ('build',['--vet=unused'],1)]:
                _, errors = self.invoke(engine, *flags, command=command, status=status)
                self.assertEqual(len(errors), 0 if status==0 else 2, errors)
                self.assertTrue(all(error['type']=='error' for error in errors))
            _, errors = self.invoke(engine, '--vet=immutable')
            self.assertEqual(errors, [])

    def test_default_apply_coalesces_import_and_semicolon_edits(self):
        text = 'package main\nimport "base:builtin";\nUnused::struct{x:int}\nmain::proc(){\nvalue:>1;\n_=value\n}\n'
        for engine in compiler_engines():
            self.write(text)
            _, errors = self.invoke(engine, '--apply')
            updated = self.source.read_text()
            self.assertNotIn('import ', updated)
            self.assertNotIn(';', updated)
            self.assertIn('Unused::struct', updated)
            self.assertEqual([error['code'] for error in errors], [] if engine == 'rust' else ['thor/unused-type'])

    def test_namespace_aliases_of_one_package_and_comptime_uses_are_distinguished(self):
        text = '''package main
import first "core:math"
import second "core:math"
VALUE::#run second.sqrt(f64(4))
main::proc(){_=VALUE}
'''
        errors, updated = self.reports(text, '--apply')
        self.assertEqual(errors, [])
        self.assertNotIn(b'import first', updated)
        self.assertIn(b'import second', updated)

    def test_generated_set_support_does_not_count_as_source_import_usage(self):
        text = 'package main\nimport "thor:sets"\nmain::proc(){s:=set[int]{1};delete(s)}\n'
        errors, updated = self.reports(text, '--apply')
        self.assertEqual([error['code'] for error in errors],['thor/unused-import'])
        self.assertIn('manual_review',errors[0])
        self.assertEqual(updated,text.encode())

    def test_import_removals_share_one_compiler_validation_batch(self):
        (self.app/'library').mkdir()
        (self.app/'library/main.thor').write_text('package library\nmarker::1\n')
        self.write('package main\n'+''.join(f'import unused_{i} "library"\n' for i in range(48))+'main::proc(){}\n')
        profile = self.root/'profile.json'
        result = subprocess.run([str(native.RUST),'vet',str(self.app),'--vet=unused','-json-errors',
                                 '--output-dir',str(self.output)],cwd=self.root,capture_output=True,text=True,
                                env={**os.environ,'THOR_PROFILE':str(profile)},timeout=90)
        self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
        errors = json.loads(result.stderr)['errors']
        self.assertEqual(len(errors), 48, errors)
        self.assertTrue(all(error['code']=='thor/unused-import' and 'fix' in error for error in errors))
        self.assertEqual(json.loads(profile.read_text())['counters'].get('vet.validation_checks'), 1)

    def test_apply_preserves_runtime_and_intentional_init_imports_in_unchecked_builds(self):
        (self.app/'startup').mkdir()
        (self.app/'startup/main.thor').write_text('package startup\nimport "core:fmt"\nimport "base:runtime"\n@(init) start::proc "contextless"(){context=runtime.default_context();fmt.println("initialized")}\n')
        text = ('package main\nimport "base:builtin"\nimport _ "startup"\nimport "core:fmt"\n'
                'Unused::struct{x:int}\nmain::proc(){fmt.println("ready")}\n')
        for engine in compiler_engines():
            self.write(text)
            self.invoke(engine,'--vet=unused','--apply')
            for flags in (['-debug'], native.UNCHECKED):
                result, errors = self.invoke(engine,'--vet=unused',*flags,command='run')
                self.assertEqual(result.stdout, 'initialized\nready\n')
                self.assertEqual([error['code'] for error in errors], [] if engine=='rust' else ['thor/unused-type'])

    def test_unused_namespace_preserves_transitive_native_init_and_fini(self):
        hooks=self.app/'hooks';hooks.mkdir()
        (hooks/'hooks.odin').write_text('''package hooks
import "core:fmt"
import "base:runtime"
@(init) start::proc "contextless"(){context=runtime.default_context();fmt.println("start")}
@(fini) stop::proc "contextless"(){context=runtime.default_context();fmt.println("stop")}
''')
        wrapper=self.app/'wrapper';wrapper.mkdir()
        (wrapper/'wrapper.thor').write_text('package wrapper\nimport hooks "../hooks"\n')
        self.write('package main\nimport w "wrapper"\nimport "core:math"\nimport "core:fmt"\nmain::proc(){fmt.println("main")}\n')
        self.invoke('rust','--vet=unused','--apply')
        self.assertIn('import w "wrapper"',self.source.read_text())
        self.assertNotIn('"core:math"',self.source.read_text())
        for flags in ([], ['-disable-assert'],native.UNCHECKED):
            result,_=self.invoke('rust',*flags,command='run')
            self.assertEqual(result.stdout,'start\nmain\nstop\n')

    def test_query_of_loaded_package_keeps_an_otherwise_unused_import(self):
        plugin=self.app/'plugin';plugin.mkdir()
        (plugin/'plugin.odin').write_text('package sample_plugin\nValue::17\n')
        self.write('package main\nimport "plugin"\nimport intr "base:intrinsics"\n'
                   'import "core:fmt"\nName::"sample_plugin"\n'
                   'main::proc(){fmt.println(intr.is_package_imported(Name))}\n')
        self.invoke('rust','--vet=unused','--apply')
        self.assertIn('import "plugin"',self.source.read_text())
        for flags in ([], ['-disable-assert'],native.UNCHECKED):
            result,_=self.invoke('rust',*flags,command='run')
            self.assertEqual(result.stdout,'true\n')

    def test_sdk_wrapper_and_project_importer_stay_manual(self):
        wrapper=self.app/'wrapper';wrapper.mkdir()
        (wrapper/'wrapper.odin').write_text('package wrapper\nimport "core:thread"\n')
        text=('package main\nimport w "wrapper"\nimport t "core:thread"\n'
              'import "core:math"\nmain::proc(){}\n')
        errors,updated=self.reports(text,'--apply')
        self.assertEqual(updated,text.replace('import "core:math"\n','').encode())
        self.assertEqual(len(errors),2,errors)
        for error in errors:
            self.assertEqual(error['code'],'thor/unused-import')
            self.assertIn('dependencies',error['manual_review'])
            self.assertNotIn('fix',error)
        self.assertEqual(self.reports(updated.decode(),'--apply')[1],updated)

    def test_registration_only_sdk_codec_import_is_retained(self):
        text='package main\nimport png "core:image/png"\nmain::proc(){}\n'
        _,updated=self.reports(text,'--apply')
        self.assertEqual(updated,text.encode())

    def test_apply_reports_native_warnings_in_the_edited_file(self):
        self.write('// 😀\r\npackage main\r\nimport "core:math"\r\n'
                   '@(deprecated="use newer") old::proc(){}\r\nmain::proc(){old()}\r\n')
        _,applied=self.invoke('rust','--vet=unused','--apply')
        _,fresh=self.invoke('rust','--vet=unused')
        self.assertEqual(len(fresh),1)
        self.assertIn('deprecated',fresh[0]['msgs'][0])
        self.assertEqual(applied,fresh)


if __name__ == '__main__':
    unittest.main()
