"""Publish contracts, real macOS applications and native dependency relocation."""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import plistlib
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile

from tests.native_paths import thor_launcher

ROOT = Path(__file__).resolve().parents[1]


def options(**values):
    defaults = dict(app_name=None, app_id=None, app_version=None, app_icon=None,
                    app_type=None, app_resource=[], app_library=[], publish_dir=None)
    return SimpleNamespace(**(defaults | values))


def pe_file(path, imports=(), delayed=()):
    """Small valid PE headers/import sections, sufficient for dependency inspection."""
    data = bytearray(4096)
    data[:2] = b'MZ'
    struct.pack_into('<I', data, 0x3c, 128)
    data[128:132] = b'PE\0\0'
    struct.pack_into('<HHIIIHH', data, 132, 0x8664, 1, 0, 0, 0, 240, 0)
    optional = 152
    struct.pack_into('<H', data, optional, 0x20b)
    struct.pack_into('<Q', data, optional + 24, 0x140000000)
    struct.pack_into('<I', data, optional + 108, 16)
    struct.pack_into('<8sIIII', data, optional + 240, b'.rdata\0\0', 0xc00, 0x1000, 0xc00, 0x200)
    for directory, table, names, items, width in [(1, 0x1000, 0x1400, imports, 20), (13, 0x1200, 0x1600, delayed, 32)]:
        if not items:
            continue
        struct.pack_into('<II', data, optional + 112 + directory * 8, table, (len(items) + 1) * width)
        for i, name in enumerate(items):
            encoded = name.encode('ascii') + b'\0'
            data[names - 0x1000 + 0x200:names - 0x1000 + 0x200 + len(encoded)] = encoded
            offset = table - 0x1000 + 0x200 + i * width
            if directory == 1:
                struct.pack_into('<I', data, offset + 12, names)
            else:
                struct.pack_into('<II', data, offset, 1, names)
            names += len(encoded)
    path.write_bytes(data)
    return path


class PublishFixture(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='thor-publish-test-')
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name).resolve()
        self.project = self.directory / 'my project'
        self.project.mkdir()
        (self.project / 'main.thor').write_text('package main\nmain::proc(){}\n')
        self.output = self.directory / 'output'
        self.output.mkdir()

    def file(self, name, content=b'content'):
        path = self.project / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
        return path

    def config(self, text):
        (self.project / 'thor.toml').write_text(text)

    def image(self, name='assets/icon.png', size=128):
        try:
            from PIL import Image
        except ImportError:
            self.skipTest('PNG/ICO publishing tests require Pillow')
        path = self.project / name
        path.parent.mkdir(parents=True, exist_ok=True)
        Image.new('RGBA', (size, size), (20, 80, 200, 128)).save(path)
        return path


@unittest.skipUnless(sys.platform == 'darwin', 'Real macOS application integration')
class MacPublishTests(PublishFixture):
    def invoke(self, command='publish', flags=(), *, source=None, cwd=None):
        if source is not None: (self.project / 'main.thor').write_text(source)
        result = subprocess.run([str(thor_launcher()), command, str(self.project), *flags],
                                cwd=cwd or self.output, capture_output=True, text=True, timeout=90)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result

    def test_visible_icon_crop_warning_is_structured_and_obeys_warning_flags(self):
        path = self.image()
        from PIL import Image
        Image.new('RGB', (12, 6), (20, 80, 200)).save(path)
        before = path.read_bytes()
        for flags, status, severity in [([], 0, 'warning'), (['-ignore-warnings'], 0, None), (['-warnings-as-errors'], 1, 'error')]:
            with self.subTest(flags=flags):
                result = subprocess.run([str(thor_launcher()), 'publish', str(self.project), '-json-errors', *flags],
                                        cwd=self.output, capture_output=True, text=True, timeout=90)
                self.assertEqual(result.returncode, status, result.stderr)
                diagnostics = json.loads(result.stderr)['errors']
                if severity is not None:
                    self.assertEqual(len(diagnostics), 1, diagnostics)
                    self.assertEqual(diagnostics[0]['type'], severity)
                    self.assertIn('visible pixels were removed', str(diagnostics[0]))
                else:
                    self.assertEqual(diagnostics, [])
                self.assertEqual(path.read_bytes(), before)
                self.assertFalse(list(self.output.glob('.thor-publish-*')))

    def test_palette_icon_with_only_transparent_padding_publishes_without_warning(self):
        path = self.image()
        from PIL import Image
        original = Image.new('P', (10, 4), 0)
        original.putpalette([255, 255, 255, 20, 80, 200] + [0] * 762)
        original.info['transparency'] = 0
        original.paste(1, (0, 0, 4, 4))
        original.save(path)
        before = path.read_bytes()
        result = self.invoke(flags=['-warnings-as-errors'])
        self.assertEqual(result.stderr, '')
        self.assertTrue((Path(result.stdout.strip()) / 'Contents/Resources/AppIcon.icns').is_file())
        self.assertEqual(path.read_bytes(), before)

    def test_real_gui_app_with_icon_moves_away_from_sources_and_preserves_arguments(self):
        self.image()
        self.file('assets/message.txt', b'copied content')
        self.file('data/defaults.txt', b'configuration')
        self.config('[publish]\nname="My Game"\nid="com.example.game"\nversion="1.2.3"\nresources=["data/"]\n')
        source = '''package main
import "thor:app"
import "core:os"
import "core:fmt"
VALUE :: #run proc() -> int {return 7}()
main :: proc() {
    path := app.resource_path("assets/message.txt")
    defer delete(path)
    data, err := os.read_entire_file(path, context.allocator); assert(err == nil); defer delete(data)
    assert(string(data) == "copied content")
    text := f"value {VALUE}"; defer delete(text)
    fmt.println(text, os.args[1])
}
'''
        # Use an ordinary named direct call, exercising cached #run + publishing.
        source = source.replace('VALUE :: #run proc() -> int {return 7}()', 'value :: fn() -> int {return 7}\nVALUE :: #run value()')
        result = self.invoke(source=source)
        artifact = Path(result.stdout.strip())
        self.assertEqual(artifact, self.output / 'My Game.app')
        info = plistlib.loads((artifact / 'Contents/Info.plist').read_bytes())
        self.assertEqual(info['CFBundleExecutable'], self.output.name)
        self.assertEqual(info['CFBundleIdentifier'], 'com.example.game')
        self.assertEqual(info['CFBundleIconFile'], 'AppIcon.icns')
        self.assertFalse((artifact / 'Contents/MacOS/ThorConsole').exists())
        self.assertEqual((artifact / 'Contents/Resources/data/defaults.txt').read_bytes(), b'configuration')
        moved = self.directory / 'Moved Application.app'; artifact.rename(moved)
        self.project.rename(self.directory / 'hidden-source')
        native = moved / 'Contents/MacOS' / info['CFBundleExecutable']
        run = subprocess.run([str(native), 'argument with spaces'], cwd='/tmp', capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout.strip(), 'value 7 argument with spaces')
        self.assertFalse(list(self.output.glob('.thor-publish-*')))
        subprocess.run(['codesign', '--verify', '--deep', '--strict', str(moved)], check=True, capture_output=True)

    def test_development_resource_lookup_is_independent_of_cwd(self):
        self.file('assets/a.txt')
        result = self.invoke('run', source='''package main
import "thor:app"
import "core:fmt"
main::proc(){path:=app.resource_path("assets/a.txt");defer delete(path);fmt.println(path)}
''')
        self.assertEqual(Path(result.stdout.strip()), self.project / 'assets/a.txt')

    def test_console_mode_is_explicit_and_shell_quotes_executable(self):
        result = self.invoke(flags=['--app-type', 'console', '-out:an executable\'s name'])
        artifact = Path(result.stdout.strip())
        info = plistlib.loads((artifact / 'Contents/Info.plist').read_bytes())
        self.assertEqual(info['CFBundleExecutable'], 'ThorConsole')
        directory = artifact / 'Contents/MacOS'
        from tests.oracles.publish_deps import macho
        self.assertTrue(macho(directory / 'ThorConsole'))
        command = artifact / 'Contents/Resources/ThorConsole.command'
        self.assertEqual(subprocess.run(['sh', '-n', str(command)]).returncode, 0)
        self.assertEqual(subprocess.run(['sh', str(command)], cwd='/tmp').returncode, 0)

    def test_native_library_dependency_closure_is_copied_and_relocated(self):
        libraries = self.project / 'lib'; libraries.mkdir()
        (libraries / 'b.c').write_text('int from_b(void){return 42;}\n')
        (libraries / 'a.c').write_text('extern int from_b(void); int answer(void){return from_b();}\n')
        commands = [
            ['clang', '-dynamiclib', str(libraries / 'b.c'), '-o', str(libraries / 'libb.dylib'), '-Wl,-install_name,@rpath/libb.dylib', '-Wl,-headerpad_max_install_names'],
            ['clang', '-dynamiclib', str(libraries / 'a.c'), '-o', str(libraries / 'liba.dylib'), '-L' + str(libraries), '-lb', '-Wl,-install_name,' + str(libraries / 'liba.dylib'), '-Wl,-rpath,@loader_path', '-Wl,-headerpad_max_install_names'],
        ]
        for command in commands: subprocess.run(command, check=True, capture_output=True)
        before = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in libraries.glob('*.dylib')}
        for path in before:
            path.chmod(0o444)
        source = '''package main
foreign import native "lib/liba.dylib"
foreign native { answer :: proc "c" () -> i32 --- }
main::proc(){assert(answer()==42)}
'''
        result = self.invoke(source=source)
        artifact = Path(result.stdout.strip())
        bundled = artifact / 'Contents/Frameworks'
        self.assertEqual(sorted(p.name for p in bundled.iterdir()), ['liba.dylib', 'libb.dylib'])
        self.assertTrue(all(hashlib.sha256(p.read_bytes()).hexdigest() == digest for p, digest in before.items()))
        self.assertTrue(all(p.stat().st_mode & 0o777 == 0o444 for p in before))
        self.project.rename(self.directory / 'moved-source')
        binary = artifact / 'Contents/MacOS/output'
        run = subprocess.run([str(binary)], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        dependencies = subprocess.check_output(['otool', '-L', str(bundled / 'liba.dylib')], text=True)
        self.assertIn('@loader_path/libb.dylib', dependencies)

    def test_versioned_framework_is_copied_with_internal_links_and_resigned(self):
        framework = self.project / 'Answer.framework'
        version = framework / 'Versions/A'
        resources = version / 'Resources'; resources.mkdir(parents=True)
        info = {'CFBundleExecutable':'Answer','CFBundleIdentifier':'local.thor.answer-framework',
                'CFBundlePackageType':'FMWK','CFBundleVersion':'1.0.0'}
        (resources / 'Info.plist').write_bytes(plistlib.dumps(info))
        (framework / 'Versions/Current').symlink_to('A', target_is_directory=True)
        (framework / 'Answer').symlink_to('Versions/Current/Answer')
        (framework / 'Resources').symlink_to('Versions/Current/Resources', target_is_directory=True)
        native = self.project / 'answer.c'; native.write_text('int answer(void){return 42;}\n')
        subprocess.run(['clang','-dynamiclib',str(native),'-o',str(version / 'Answer'),
                        '-Wl,-install_name,' + str(version / 'Answer'),'-Wl,-headerpad_max_install_names'],check=True,capture_output=True)
        source = '''package main
foreign import native "system:Answer.framework"
foreign native { answer :: proc "c" () -> i32 --- }
main::proc(){assert(answer()==42)}
'''
        artifact = Path(self.invoke(source=source, flags=['-extra-linker-flags:-F"' + str(self.project) + '"']).stdout.strip())
        copied = artifact / 'Contents/Frameworks/Answer.framework'
        self.assertTrue((copied / 'Answer').is_symlink())
        self.assertTrue((copied / 'Versions/Current').is_symlink())
        self.project.rename(self.directory / 'hidden-framework-source')
        run = subprocess.run([str(artifact / 'Contents/MacOS/output')],capture_output=True,text=True)
        self.assertEqual(run.returncode,0,run.stderr)

    def test_declared_dynamic_plugin_loads_from_bundled_rpath(self):
        native = self.file('plugin.c', b'int answer(void){return 42;}\n')
        library = self.project / 'plugin.dylib'
        subprocess.run(['clang','-dynamiclib',str(native),'-o',str(library),
                        '-Wl,-install_name,@rpath/plugin.dylib','-Wl,-headerpad_max_install_names'],check=True,capture_output=True)
        source = '''package main
import "core:dynlib"
main::proc(){
    library,ok:=dynlib.load_library("@rpath/plugin.dylib");assert(ok)
    defer dynlib.unload_library(library)
    pointer,found:=dynlib.symbol_address(library,"answer");assert(found)
    answer:=cast(proc "c" ()->i32)pointer
    assert(answer()==42)
}
'''
        artifact = Path(self.invoke(source=source, flags=['--app-library','plugin.dylib']).stdout.strip())
        self.project.rename(self.directory / 'hidden-plugin-source')
        run = subprocess.run([str(artifact / 'Contents/MacOS/output')],capture_output=True,text=True)
        self.assertEqual(run.returncode,0,run.stderr)

    @unittest.skipUnless(os.environ.get('THOR_TEST_LAUNCH_SERVICES') == '1',
                         'Set THOR_TEST_LAUNCH_SERVICES=1 outside the shell sandbox for Finder launch integration')
    def test_finder_gui_launch_runs_without_a_terminal_wrapper(self):
        source = '''package main
import "core:os"
main::proc(){err:=os.write_entire_file(os.args[1],"GUI launch succeeded");assert(err==nil)}
'''
        artifact = Path(self.invoke(source=source).stdout.strip())
        marker = self.output / 'finder-result.txt'
        opened = subprocess.run(['open','-n','-W',str(artifact),'--args',str(marker)],capture_output=True,text=True,timeout=30)
        self.assertEqual(opened.returncode,0,opened.stderr)
        self.assertEqual(marker.read_text(),'GUI launch succeeded')
        info = plistlib.loads((artifact / 'Contents/Info.plist').read_bytes())
        self.assertEqual(info['CFBundleExecutable'],'output')

    def test_republishing_updates_only_managed_app(self):
        self.file('assets/old.txt')
        first = Path(self.invoke().stdout.strip())
        (self.project / 'assets/old.txt').unlink()
        self.file('assets/new.txt')
        second = Path(self.invoke().stdout.strip())
        self.assertEqual(first, second)
        self.assertFalse((second / 'Contents/Resources/assets/old.txt').exists())
        self.assertTrue((second / 'Contents/Resources/assets/new.txt').exists())

    def test_publish_compiler_errors_keep_original_source_locations_and_previous_app(self):
        artifact = Path(self.invoke().stdout.strip())
        before = (artifact / 'Contents/MacOS/output').read_bytes()
        (self.project / 'main.thor').write_text('package main\nmain::proc(){\n    x:int="wrong"\n    _=x\n}\n')
        result = subprocess.run([str(thor_launcher()), 'publish', str(self.project), '-json-errors'],
                                cwd=self.output, capture_output=True, text=True)
        self.assertEqual(result.returncode, 1, result.stdout)
        diagnostics = json.loads(result.stderr)['errors']
        self.assertTrue(any(d.get('pos', {}).get('file') == str(self.project / 'main.thor') for d in diagnostics), diagnostics)
        self.assertEqual((artifact / 'Contents/MacOS/output').read_bytes(), before)
        self.assertFalse(list(self.output.glob('.thor-publish-*')))

    def test_debug_allocation_tracking_accepts_owned_resource_paths(self):
        result = self.invoke(flags=['-debug', '--no-sanitize'], source='''package main
import "thor:app"
main::proc(){path:=app.resource_path("assets/file.txt");defer delete(path)}
''')
        artifact = Path(result.stdout.strip())
        run = subprocess.run([str(artifact / 'Contents/MacOS/output')], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stderr, '')
        self.assertTrue((artifact / 'Contents/Resources/Debug').is_dir())

    def test_bad_publish_config_does_not_affect_ordinary_builds(self):
        self.config('[publish\nmalformed')
        self.invoke('build')
        self.assertTrue((self.output / 'output').is_file())

    def test_resource_helper_checks_on_linux_target(self):
        source = 'package main\nimport "thor:app"\nmain::proc(){p:=app.resource_path("assets/data.txt");delete(p)}\n'
        self.invoke('check', ['-target:linux_amd64'], source=source)

    def test_publish_flags_are_not_accepted_by_build(self):
        result = subprocess.run([str(thor_launcher()), 'build', str(self.project), '--app-type', 'gui'], capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn('only supported by thor publish', result.stderr)
