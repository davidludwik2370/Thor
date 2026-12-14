"""Real CodeLLDB/DAP checks against executables built with ordinary Odin."""
import ast
from collections import deque
import json
import os
from pathlib import Path
import queue
import shlex
import shutil
import subprocess
import tempfile
import threading
import time
import unittest

from tests.native_paths import thor_launcher
ROOT = Path(__file__).resolve().parents[1]
THOR = Path(os.environ.get('THOR_TEST_COMPILER', thor_launcher()))


def backend_path():
    configured = os.environ.get('THOR_CODELLDB')
    if configured:
        return Path(configured)
    extensions = Path.home() / '.vscode/extensions'
    matches = list(extensions.glob('vadimcn.vscode-lldb-*'))
    return max(matches, key=lambda p: p.stat().st_mtime) if matches else None


class DAP:
    def __init__(self, directory, *, bridge=None, trace=None):
        self.trace = trace
        self.log = tempfile.TemporaryFile()
        self.process = subprocess.Popen(['node', str(bridge or ROOT/'editors/vscode/debug-adapter.js'), str(backend_path())],
            cwd=directory, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.log)
        self.messages = queue.Queue()
        self.events = []
        self.responses = {}
        self.seq = 0
        self.commands = {}
        self.recent = deque(maxlen=24)
        self.reader = threading.Thread(target=self.read, daemon=True)
        self.reader.start()

    def read(self):
        try:
            while True:
                headers = {}
                while True:
                    line = self.process.stdout.readline()
                    if not line:
                        self.messages.put({'eof': True})
                        return
                    if line == b'\r\n':
                        break
                    key, value = line.decode().split(':', 1)
                    headers[key.lower()] = value.strip()
                message=json.loads(self.process.stdout.read(int(headers['content-length'])))
                if self.trace is not None:self.trace.append({'direction':'received','message':message})
                self.messages.put(message)
        except Exception as error:
            self.messages.put({'error': str(error)})

    def send(self, command, arguments=None):
        self.seq += 1
        message={'seq': self.seq, 'type': 'request', 'command': command, 'arguments': arguments or {}}
        data = json.dumps(message).encode()
        if self.trace is not None:self.trace.append({'direction':'sent','message':message})
        self.commands[self.seq] = command
        self.process.stdin.write(f'Content-Length: {len(data)}\r\n\r\n'.encode()+data)
        self.process.stdin.flush()
        return self.seq

    def diagnostics(self, waiting):
        self.log.flush()
        self.log.seek(0)
        stderr=self.log.read().decode(errors='replace')[-8000:]
        recent='\n'.join(self.recent)
        return f"Timed out waiting for {waiting}. Adapter exit: {self.process.poll()}.\nRecent DAP messages:\n{recent}\nAdapter stderr:\n{stderr}"

    def next(self, timeout, *, waiting='a debugger message'):
        try:value = self.messages.get(timeout=timeout)
        except queue.Empty:raise TimeoutError(self.diagnostics(waiting)) from None
        if 'eof' in value or 'error' in value:
            self.log.seek(0)
            raise AssertionError((value,self.log.read().decode()))
        if value['type'] == 'event':
            summary=value['event']
            if value['event']=='output':summary+=': '+str(value.get('body',{}).get('output',''))[-1000:]
            self.recent.append('event '+summary)
            self.events.append(value)
        elif value['type'] == 'response':
            self.recent.append(f"response {value.get('command')} success={value.get('success')}")
            self.responses[value['request_seq']] = value
        else:
            raise AssertionError(f'Unexpected reverse request: {value}')

    def response(self, seq, timeout=30):
        deadline = time.monotonic()+timeout
        command=self.commands.get(seq,f'request {seq}')
        while seq not in self.responses:
            remaining=deadline-time.monotonic()
            if remaining<=0:raise TimeoutError(self.diagnostics(command))
            self.next(remaining,waiting=command)
        response = self.responses.pop(seq)
        self.commands.pop(seq,None)
        if not response.get('success'):
            raise AssertionError(response)
        return response.get('body',{})

    def request(self, command, arguments=None, *, timeout=30):
        return self.response(self.send(command,arguments),timeout=timeout)

    def event(self, event, timeout=30):
        deadline = time.monotonic()+timeout
        while True:
            for i,message in enumerate(self.events):
                if message['event'] == event:
                    return self.events.pop(i).get('body',{})
            remaining=deadline-time.monotonic()
            if remaining<=0:raise TimeoutError(self.diagnostics('event '+event))
            self.next(remaining,waiting='event '+event)

    def close(self):
        try:
            if self.process.poll() is None:
                # Cleanup is best effort after a failed launch. A stuck native
                # request must not add another full test deadline or mask the
                # original failure with a second cleanup exception.
                try:self.request('disconnect',{'terminateDebuggee':True},timeout=2)
                except (TimeoutError,AssertionError,OSError):pass
                self.process.stdin.close()
                try:self.process.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    self.process.terminate()
                    try:self.process.wait(timeout=3)
                    except subprocess.TimeoutExpired:pass
        finally:
            if self.process.poll() is None:
                self.process.kill()
                self.process.wait(timeout=5)
            if not self.process.stdin.closed:
                self.process.stdin.close()
            self.process.stdout.close()
            self.reader.join(timeout=1)
            self.log.close()


def cleanup_debug_directory(temporary, *, windows=os.name=='nt'):
    # Windows can briefly retain a debugger/PDB directory handle after process
    # exit. Retry sharing/access violations only; persistent locks still fail.
    for attempt in range(40):
        try:
            temporary.cleanup()
            return
        except PermissionError as error:
            if not windows or getattr(error,'winerror',None) not in (5,32) or attempt==39:
                raise
            time.sleep(0.05)


class DebuggerCleanupTests(unittest.TestCase):
    def test_transient_windows_directory_lock_is_retried(self):
        from unittest.mock import Mock,patch
        error=PermissionError('sharing violation');error.winerror=32
        temporary=Mock();temporary.cleanup.side_effect=[error,None]
        with patch('tests.test_debugger.time.sleep'):
            cleanup_debug_directory(temporary,windows=True)
        self.assertEqual(temporary.cleanup.call_count,2)

    def test_persistent_windows_lock_remains_an_error(self):
        from unittest.mock import Mock,patch
        error=PermissionError('sharing violation');error.winerror=32
        temporary=Mock();temporary.cleanup.side_effect=error
        with patch('tests.test_debugger.time.sleep'),self.assertRaises(PermissionError):
            cleanup_debug_directory(temporary,windows=True)
        self.assertGreater(temporary.cleanup.call_count,1)
        self.assertLessEqual(temporary.cleanup.call_count,50)

    def test_unrelated_or_nonwindows_permission_errors_are_not_retried(self):
        from unittest.mock import Mock,patch
        for windows,code in [(False,32),(True,13)]:
            error=PermissionError('permission denied');error.winerror=code
            temporary=Mock();temporary.cleanup.side_effect=error
            with patch('tests.test_debugger.time.sleep'),self.assertRaises(PermissionError):
                cleanup_debug_directory(temporary,windows=windows)
            temporary.cleanup.assert_called_once()


@unittest.skipUnless(backend_path() and shutil.which('node') and shutil.which('odin'), 'CodeLLDB, Node and Odin required')
class DebuggerTests(unittest.TestCase):
    def test_native_runtime_view_breakpoint_uses_the_original_library_source(self):
        directory,_=self.build('''package main
import formatting "thor:format"
main::proc(){
    buffer:formatting.Buffer
    formatting.buffer_init(&buffer)
    formatting.buffer_destroy(&buffer)
}
''')
        library=ROOT/'runtime/format/buffer.odin'
        line=next(i for i,text in enumerate(library.read_text().splitlines(),1) if 'buffer.scratch={storage=' in text)
        client=self.launch(directory,library,[line])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(library),line),frame)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_migrated_native_debug_command_keeps_breakpoints_and_step_into(self):
        temporary=tempfile.TemporaryDirectory(prefix='thor-migrated-dap-')
        self.addCleanup(cleanup_debug_directory,temporary)
        root=Path(temporary.name).resolve()
        original=root/'original'/'sample'
        original.mkdir(parents=True)
        (original/'main.odin').write_text('''package main
double :: proc(x: int) -> int {
\treturn x*2
}
main :: proc() {
\tvalue := 7
\tdoubled := double(value)
\tif doubled != 14 { panic("result") }
}
''')
        directory=root/'converted'/'sample'
        command=shlex.join(['odin','build',str(original),'-debug','-vet','-thread-count:1',
            '-out:'+str(original/('program.exe' if os.name=='nt' else 'program'))])
        migrated=subprocess.run([str(THOR),'migrate',str(original),'--output-dir',str(directory.parent),
            '--command',command],cwd=root,capture_output=True,text=True,timeout=90)
        self.assertEqual(migrated.returncode,0,migrated.stdout+migrated.stderr)
        corrected=subprocess.run([str(THOR),'vet',str(directory),'--apply','-thread-count:1'],
            cwd=root,capture_output=True,text=True,timeout=90)
        self.assertEqual(corrected.returncode,0,corrected.stdout+corrected.stderr)
        self.assertIn('double :: fn',(directory/'main.thor').read_text())
        arguments=shlex.split(migrated.stdout)
        arguments[0]=str(THOR)
        built=subprocess.run([*arguments,'--output-dir',str(directory/'generated')],
            cwd=root,capture_output=True,text=True,timeout=90)
        self.assertEqual(built.returncode,0,built.stdout+built.stderr)
        source=directory/'main.thor'
        client=self.launch(directory,source,[7])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        if frame['source']['path']==str(source) and frame['line']==2:
            client.request('next',{'threadId':thread})
            thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),3),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'x','context':'watch'})
        self.assertEqual(value['result'],'7',value)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_deferred_branch_location_steps_into_original_user_call(self):
        text='''package main
import "base:runtime"
observe::proc(loc:runtime.Source_Code_Location){
    line:=loc.line
    _=line
}
main::proc(){
    defer observe(#branch_location)
    value:=7
    _=value
    return
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[11])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),11),frame)
        observed=[]
        for _ in range(8):
            client.request('stepIn',{'threadId':thread})
            thread,frame=self.frame(client)
            observed.append(frame)
            if frame['name'].split('::')[-1]=='observe' and frame['line']==4:
                break
        self.assertEqual((frame['source'].get('path'),frame['line']),
                         (str(source),4),observed)
        self.assertEqual(frame['name'].split('::')[-1],'observe',observed)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'loc.line','context':'watch'})
        self.assertEqual(value['result'],'11',value)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_static_readonly_slice_literals_keep_source_breakpoints_and_values(self):
        text='''package main
GLOBAL :> []int{1,2}
main::proc(){
    values :> []int{7,8}
    total:=values[0]+values[1]+GLOBAL[0]
    if total!=16 {panic("literal values")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,6])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        for expression,expected in [('values.len','2'),('values.data[1]','8')]:
            value=client.request('evaluate',{'frameId':frame['id'],'expression':expression,'context':'watch'})
            self.assertEqual(value['result'],expected,value)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'total','context':'watch'})
        self.assertEqual(value['result'],'16',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_vet_corrections_keep_function_breakpoints_and_immutable_locals(self):
        text='''package main
INPUT:int=3
twice::proc(value:int)->int {
    doubled:=value*2
    return doubled
}
main::proc(){
    n:=INPUT
    result:=twice(n)
    if result!=6 {panic("result")}
}
'''
        directory,source=self.build(text,vet=True)
        self.assertIn('twice::fn',source.read_text())
        self.assertIn('doubled:>',source.read_text())
        client=self.launch(directory,source,[4,10])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),4),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'doubled','context':'watch'})
        self.assertEqual(value['result'],'6',value)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),10),frame)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_unused_attribute_keeps_original_breakpoints_and_locals(self):
        text='''package main
INPUT:int=3
main::proc(){
    @(unused) held:=INPUT+4
    if true do @(unused) scoped:=INPUT+1
    reached:=INPUT+5
    if reached!=8 {panic("result")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[6])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'held','context':'watch'})
        self.assertEqual(value['result'],'7',value)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'reached','context':'watch'})
        self.assertEqual(value['result'],'8',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_unused_do_declaration_warns_and_keeps_original_stepping(self):
        text='''package main
calls:int
mark::proc()->int {
    calls+=1
    return 7
}
main::proc(){
    if true do unused:=mark()
    total:=calls
    if total!=1 {panic("initializer count")}
}
'''
        directory,source=self.build(text)
        # The line also contains the if condition. Start at its initializer.
        column=text.splitlines()[7].index('mark()')+1
        client=self.launch(directory,source,[{'line':8,'column':column},9])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        self.assertIn(frame['line'],[3,4],frame)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),9),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'total','context':'watch'})
        self.assertEqual(value['result'],'1',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_map_comprehension_keys_keep_breakpoints_and_step_into_user_code(self):
        text='''package main
key::proc(values:[]int)->int {
    values[0]+=1
    return values[0]
}
main::proc(){
    values:=[]int{1}
    table:=map[int]int{key(values)=x for x in 0..<1}
    last:=values[0]+table[2]
    delete(table)
    if last!=2 {panic("key evaluation")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[8,9])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        self.assertIn(frame['line'],[2,3],frame)
        self.assertIn('key',frame['name'])
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),9),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'last','context':'watch'})
        self.assertEqual(value['result'],'2',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_parenthesized_optional_tuple_retains_locals_and_original_step_locations(self):
        text='''package main
pair::proc(values:[]int)->(int,[]int,bool) {
    return 7,values,true
}
main::proc(){
    values :> []int{2}
    count,view :> (pair(values) or_panic)
    total:=count+view[0]
    if total!=9 {panic("tuple")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[7,8])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        self.assertIn(frame['line'],[2,3],frame)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'total','context':'watch'})
        self.assertEqual(value['result'],'9',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_mut_annotation_keeps_original_breakpoints_and_slice_values(self):
        text='''package main
copy_values::proc(source, #mut destination:[]int) {
    copy(destination, source)
}
main::proc(){
    source :> []int{7,8}
    destination := []int{0,0}
    copy_values(source, destination)
    last:=destination[1]
    if last!=8 {panic("slice permissions")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[8,9])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        self.assertIn(frame['line'],[2,3],frame)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),9),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'last','context':'watch'})
        self.assertEqual(value['result'],'8',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_comprehension_breakpoint_steps_into_original_output_and_returns(self):
        text='''package main
transform::proc(value:int)->int {
    return value*2
}
main::proc(){
    values:=[transform(x) for x in 0..<3 if x>0]
    last:=values[1]
    delete(values)
    if last!=4 {panic("comprehension")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[6,7])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        self.assertIn(frame['line'],[2,3],frame)
        self.assertIn('transform',frame['name'])
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'last','context':'watch'})
        self.assertEqual(value['result'],'4',value)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_comprehension_or_else_breakpoint_and_step_into_the_real_call(self):
        text='''package main
get::proc(value:int)->(int,bool) {
    return value*2,value>0
}
main::proc(){
    values:=[(get(x) or_else 2)**2 for x in 0..<3]
    last:=values[2]
    delete(values)
    if last!=16 {panic("optional comprehension")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[6,7])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        self.assertIn(frame['line'],[2,3],frame)
        self.assertIn('get',frame['name'])
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],8,frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'last','context':'watch'})
        self.assertEqual(value['result'],'16',value)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_constant_concatenation_keeps_original_breakpoints_and_step_lines(self):
        text='''package main
A::[1,2]
B::[3]
main::proc(){
    combined:=A ++ B ++ [4]
    last:=combined[3]
    total:=combined[0]+last
    if total!=5 {panic("concatenation")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,7])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'last','context':'watch'})
        self.assertEqual(value['result'],'4',value)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_or_panic_keeps_original_breakpoints_and_result_storage(self):
        text='''package main
get::proc(n:int)->(int,bool){return n,true}
main::proc(){
    value:=get(7) or_panic
    next:=value+1
    if next!=8 {panic("optional result")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[4,6])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),4),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'value','context':'watch'})
        self.assertEqual(value['result'],'7',value)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_dynamic_pure_results_keep_original_frames_and_live_caller_storage(self):
        text='''package main
build::fn(n:int)->[dynamic]int{
    points:[dynamic]int
    for i in 0..<n{append(&points,i)}
    return points
}
main::proc(){
    n:=3
    points:=build(n)
    defer delete(points)
    append(&points,9)
    if len(points)!=4||points[3]!=9{panic("wrong dynamic result")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,11])
        for line,expected_length in [(5,'3'),(11,'3')]:
            thread,frame=self.frame(client)
            self.assertEqual((frame['source']['path'],frame['line']),(str(source),line),frame)
            length=client.request('evaluate',{'frameId':frame['id'],'expression':'points.len','context':'watch'})
            self.assertEqual(length['result'],expected_length,length)
            client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_inferred_owned_pure_results_keep_source_frames_and_result_values(self):
        text='''package main
build::fn(n:int)->(result:=[]int{0}){
    values:=make([]int,1)
    values[0]=n
    return values
}
main::proc(){
    n:=3
    values:=build(n)
    defer delete(values)
    values[0]+=1
    if values[0]!=4{panic("inferred result")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,11])
        for line,expression,expected in [(5,'n','3'),(11,'values.len','1')]:
            thread,frame=self.frame(client)
            self.assertEqual((frame['source']['path'],frame['line']),(str(source),line),frame)
            value=client.request('evaluate',{'frameId':frame['id'],'expression':expression,'context':'watch'})
            self.assertEqual(value['result'],expected,value)
            client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_generic_nonreturning_arm_skips_specialization_helpers_when_stepping(self):
        text='''package main
stop::proc()->!{panic("unexpected")}
choose::proc(callback:$P)->int{
    value:=switch{
        case true:7
        case:callback()
    }
    return value
}
main::proc(){value:=choose(stop);if value!=7{panic("wrong result")}}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'value','context':'watch'})
        self.assertEqual(value['result'],'7',value)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_nonreturning_switch_arms_keep_original_breakpoints_and_step_lines(self):
        text='''package main
Kind::enum{A,B}
stop::proc()->!{panic("unexpected")}
main::proc(){
    kind:Kind=.A
    first:=switch kind{case .A:7;case .B:unreachable()}
    second:=switch{case first==7:9;case:stop()}
    total:=first+second
    if total!=16{panic("incorrect results")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[6,8])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        for name,expected in [('first','7'),('second','9')]:
            value=client.request('evaluate',{'frameId':frame['id'],'expression':name,'context':'watch'})
            self.assertEqual(value['result'],expected,value)
        # ARM64 CodeLLDB can hit the landing-line breakpoint again after a step,
        # including with native Odin. The mapped stops have now been checked.
        client.request('setBreakpoints',{'source':{'path':str(source)},'breakpoints':[]})
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_partial_and_exhaustive_enum_switch_step_over_original_lines(self):
        text='''package main
Kind::enum{A,B}
main::proc(){
    kind:Kind=.A
    first:=switch kind{case .A:7;case .B:panic("unreachable")}
    second:=#partial switch kind{case .A:9;case:panic("unreachable")}
    total:=first+second
    if total!=16 {panic("incorrect results")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,7])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        for name,expected in [('first','7'),('second','9')]:
            value=client.request('evaluate',{'frameId':frame['id'],'expression':name,'context':'watch'})
            self.assertEqual(value['result'],expected,value)
        # Release the verified landing-line breakpoint before final execution.
        client.request('setBreakpoints',{'source':{'path':str(source)},'breakpoints':[]})
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_graph_copy_breakpoint_and_step_over_keep_original_thor_locations(self):
        text='''package main
import "thor:basic"
Node::struct{value:int,next:^Node}
main::proc(){
    source:=Node{value=7}
    source.next=&source
    copy,err:=basic.deepclone(&source)
    if err!=.None {panic("clone")}
    copied_value:=copy.value
    if copied_value!=7||copy.next!=copy {panic("graph")}
    free_error:=basic.deepfree(copy)
    if free_error!=.None {panic("free")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[7,9,11])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),9),frame)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),11),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'copied_value','context':'watch'})
        self.assertEqual(value['result'],'7',value)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_dynamic_width_steps_into_original_width_function(self):
        text='''package main
width_for::proc()->int {
    return 6
}
main::proc(){
    text:=f"value {12:{width_for()}}"
    assert(text=="value     12")
    delete(text)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[6,7])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        self.assertIn(frame['line'],[2,3],frame)
        self.assertIn('width_for',frame['name'])
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_decimal_format_field_step_into_uses_original_thor_locations(self):
        text='''package main
make_ratio::proc()->Rational {
    return Rational(1,3)
}
main::proc(){
    text:=f"value {make_ratio():.20f}"
    assert(text=="value 0.33333333333333333333")
    delete(text)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[6,7])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        self.assertIn(frame['line'],[2,3],frame)
        self.assertIn('make_ratio',frame['name'])
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_builtin_shadows_keep_shifted_maps_and_user_argument_breakpoints(self):
        text='''package main
import native "base:builtin"
identity::proc(value:int)->int {
    return value
}
type_of::proc(value:int)->int {
    return value+1
}
main::proc(){
    values:=[4,5,6]
    i:=-1
    result:=type_of(identity(values[i]))
    native.assert(result==7)
}
'''
        directory,source=self.build(text)
        line=text.splitlines()[11]
        column=line.index('identity')+1
        client=self.launch(directory,source,[{'line':12,'column':column},13])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),12),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        self.assertIn(frame['line'],[3,4],frame)
        self.assertIn('identity',frame['name'])
        if frame['line']==3:
            client.request('next',{'threadId':thread})
            thread,frame=self.frame(client)
            self.assertEqual(frame['line'],4,frame)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],13,frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'result','context':'watch'})
        self.assertEqual(value['result'],'7',value)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_typed_loop_bindings_break_step_and_show_original_variable_types(self):
        text='''package main
main::proc(){
    values:=[10,20]
    sum:=0
    for value,(index:i8) in values {
        sum+=value+int(index)
    }
    assert(sum==31)
    for number:f64 in 1..=2 {
        sum+=int(number)
    }
    assert(sum==34)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[6,10,12])
        for expected_line,name,expected_value in [(6,'index','0'),(6,'index','1'),(10,'number','1'),(10,'number','2')]:
            thread,frame=self.frame(client)
            self.assertEqual((frame['source']['path'],frame['line']),(str(source),expected_line),frame)
            scopes=client.request('scopes',{'frameId':frame['id']})['scopes']
            variables=[v for scope in scopes if not scope['expensive'] for v in client.request('variables',{'variablesReference':scope['variablesReference']})['variables']]
            self.assertTrue(any(v['name']==name for v in variables),variables)
            self.assertFalse(any(v['name'].startswith('__thor_') for v in variables),variables)
            value=client.request('evaluate',{'frameId':frame['id'],'expression':name,'context':'watch'})
            if os.name=='nt':
                # Native Odin PDBs expose the ABI type names, as verified with
                # the same plain-Odin/CodeLLDB control (no Thor source maps).
                self.assertIn(value['type'], {'i8','signed char'} if name=='index' else {'f64','double'})
            else:
                self.assertIn('i8' if name=='index' else 'f64',value['type'])
            rendered=value['result']
            if name=='index':
                # LLDB's native i8 formatter displays character escapes.
                if rendered.startswith("'"):rendered=str(ord(ast.literal_eval(rendered)))
            self.assertEqual(rendered,expected_value,value)
            client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],12,frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_typed_range_step_into_skips_bound_helpers(self):
        text='''package main
main::proc(){
    sum:=0.0
    for number:f64 in 1..=2 {
        sum+=number
    }
    assert(sum==3)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[4,7])
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],4,frame)
        for _ in range(12):
            client.request('stepIn',{'threadId':thread})
            thread,frame=self.frame(client)
            self.assertEqual(frame['source']['path'],str(source),frame)
            if frame['line']==5:break
        self.assertEqual(frame['line'],5,frame)
        client.request('setBreakpoints',{'source':{'path':str(source)},'breakpoints':[{'line':7}]})
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],7,frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_typed_index_step_into_skips_checked_conversion(self):
        text='''package main
main::proc(){
    values:=[10,20]
    sum:=0
    for value,(index:i8) in values {
        sum+=value+int(index)
    }
    assert(sum==31)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,8])
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],5,frame)
        for _ in range(12):
            client.request('stepIn',{'threadId':thread})
            thread,frame=self.frame(client)
            self.assertEqual(frame['source']['path'],str(source),frame)
            if frame['line']==6:break
        self.assertEqual(frame['line'],6,frame)
        client.request('setBreakpoints',{'source':{'path':str(source)},'breakpoints':[{'line':8}]})
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],8,frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_fstring_argument_cleanup_keeps_original_breakpoints_and_user_step_into(self):
        text='''package main
read::proc(text:string)->int{
    count:=len(text)
    return count
}
main::proc(){
    named:=f!"named {8}"
    count:=read(f"temporary {7}")
    assert(count==11 && named=="named 8")
    delete(named)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[8,9])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        observed=[]
        for _ in range(12):
            client.request('stepIn',{'threadId':thread})
            thread,frame=self.frame(client)
            observed.append((frame['source']['path'],frame['line']))
            if frame['source']['path']==str(source) and frame['line']==3:break
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),3),observed)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),9),frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_big_runtime_switch_and_local_constant_keep_original_breakpoints(self):
        text='''package main
main::proc(){
    LOCAL::#switch{case true:Integer(3);case:Integer(0)}
    selector:=LOCAL
    chosen:=switch selector {
        case 3: selector+4
        case: Integer(9)
    }
    assert(chosen==7)
    delete(selector);delete(chosen)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[6,9])
        for line in [6,9]:
            thread,frame=self.frame(client)
            self.assertEqual((frame['source']['path'],frame['line']),(str(source),line),frame)
            client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_big_compile_time_results_keep_original_breakpoints(self):
        text='''package main
VALUE::Integer(123456789012345678901234567890)
calculate::fn(n:int)->Integer{return Integer(n)**20}
main::proc(){
    value:=#run calculate(22)
    copied:=VALUE
    copied+=value
    delete(value);delete(copied)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,7])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_multi_switch_arm_and_skip_preserve_source_breakpoints(self):
        text='''package main
main::proc(){
    a,b:=1,2
    a,b=switch a {
        case 1: b,a
        case: break
    }
    assert(a==2&&b==1)
    a,b=switch {case false:9,8;case:break}
    assert(a==2&&b==1)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,8,10])
        for line in [5,8,10]:
            thread,frame=self.frame(client)
            self.assertEqual((frame['source']['path'],frame['line']),(str(source),line),frame)
            if line>=8:
                value=client.request('evaluate',{'frameId':frame['id'],'expression':'a','context':'watch'})
                self.assertEqual(value['result'],'2',value)
            client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_big_number_operators_and_updates_keep_original_step_lines(self):
        text='''package main
main::proc(){
    a:=Integer(2)
    a+=3
    b:=a*2
    delete(a);delete(b)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[4])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),4),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_big_number_literal_copy_and_property_keep_original_breakpoints(self):
        text='''package main
main::proc(){
    value:Integer=123456789012345678901234567890
    copy:=value
    rational:=Rational(22,13)
    component:=rational.numerator
    delete(value);delete(copy);delete(rational);delete(component)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[4,6])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),4),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),6),frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_automatic_using_header_preserves_breakpoints_steps_and_arguments(self):
        text='''// 😀 original header
package main
Record::struct{x:int}
read::proc(using record:Record)->int{
    value:=x+1
    return value
}
main::proc(){
    record:=Record{4}
    using record
    result:=read(record)
    assert(result==5&&x==4)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[11])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),11),frame)
        client.request('stepIn',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['name'].split('::')[-1],'read',frame)
        self.assertEqual(frame['source']['path'],str(source),frame)
        if frame['line']==4: # CodeLLDB can stop on the native procedure prologue.
            client.request('next',{'threadId':thread})
            thread,frame=self.frame(client)
        self.assertEqual(frame['line'],5,frame)
        argument=client.request('evaluate',{'frameId':frame['id'],'expression':'record.x','context':'watch'})
        self.assertEqual(argument['result'],'4',argument)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],6,frame)
        local=client.request('evaluate',{'frameId':frame['id'],'expression':'value','context':'watch'})
        self.assertEqual(local['result'],'5',local)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_breakpoint_in_shared_basic_uses_its_installed_source_map(self):
        directory,_=self.build('package main\nimport "thor:basic"\nmain::proc(){basic.print("shared breakpoint")}\n')
        basic=ROOT/'runtime/basic/basic.thor'
        line=next(i for i,text in enumerate(basic.read_text().splitlines(),1) if 'writer := os.to_stream(os.stdout)' in text)
        client=self.launch(directory,basic,[line])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(basic),line),frame)
        arguments=client.request('evaluate',{'frameId':frame['id'],'expression':'args.len','context':'watch'})
        self.assertEqual(arguments['result'],'1',arguments)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_checked_ordinary_procedure_keeps_its_frame_and_locals(self):
        text='''package main
leaf::proc(n:int)->int{
    value:=n+1
    return value
}
work::fn(n:int)->int{return leaf(n)}
main::proc(){n:=3;result:=work(n);assert(result==4)}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[3])
        thread,frame=self.frame(client)
        self.assertEqual((frame['name'],frame['line']),('leaf',3),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'n','context':'watch'})
        self.assertEqual(value['result'],'3')
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],4,frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_spread_extrema_step_over_and_optional_status_locals(self):
        text='''package main
main::proc(){
    values:=[]int{5,2,7}
    lowest,ok:=min(9,..values)
    after:=lowest+1
    assert(after==3&&ok)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[4])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),4))
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],5,frame)
        scopes=client.request('scopes',{'frameId':frame['id']})['scopes']
        variables=[v for scope in scopes if not scope['expensive'] for v in client.request('variables',{'variablesReference':scope['variablesReference']})['variables']]
        self.assertTrue(any(v['name']=='lowest' and v['value']=='2' for v in variables),variables)
        self.assertTrue(any(v['name']=='ok' and v['value']=='true' for v in variables),variables)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_step_over_inside_shared_basic_keeps_library_scope_and_arguments(self):
        directory,_=self.build('package main\nimport "thor:basic"\nmain::proc(){basic.print("shared breakpoint")}\n')
        basic=ROOT/'runtime/basic/basic.thor'
        line=next(i for i,text in enumerate(basic.read_text().splitlines(),1) if 'writer := os.to_stream(os.stdout)' in text)
        client=self.launch(directory,basic,[line])
        thread,frame=self.frame(client)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(basic),line+1),frame)
        arguments=client.request('evaluate',{'frameId':frame['id'],'expression':'args.len','context':'watch'})
        self.assertEqual(arguments['result'],'1',arguments)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_or_else_fallback_list_keeps_breakpoints_and_user_step_into(self):
        text='''package main
get::proc()->(int,int,bool){return 0,0,false}
fallback::proc(x:int)->int{
    value:=x+1
    return value
}
main::proc(){
    _,value:>get() or_else (_,fallback(7))
    after:=value+1
    if after!=9{panic("fallback result")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[8,9])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        observed=[]
        for _ in range(10):
            client.request('stepIn',{'threadId':thread})
            thread,frame=self.frame(client)
            observed.append((frame['source'].get('path'),frame['line']))
            if frame['source'].get('path')==str(source) and frame['line']==4:break
        self.assertEqual((frame['source'].get('path'),frame['line']),(str(source),4),observed)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'x','context':'watch'})
        self.assertEqual(value['result'],'7',value)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source'].get('path'),frame['line']),(str(source),9),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'value','context':'watch'})
        self.assertEqual(value['result'],'8',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_confined_mutation_helper_breakpoints_and_caller_locals(self):
        text='''package main
change::proc(out:^int){
    out^+=7
}
work::fn(n:int)->int{
    local:=n
    change(&local)
    total:=local+1
    return total
}
main::proc(){
    n:=3
    result:=work(n)
    if result!=11{panic("mutation")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[3,8])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line'],frame['name']),(str(source),3,'change'),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'*out','context':'watch'})
        self.assertEqual(value['result'],'3',value)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),8),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'local','context':'watch'})
        self.assertEqual(value['result'],'10',value)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_parallel_map_generic_callback_keeps_source_breakpoints_and_result_fields(self):
        text='''package main
import "thor:basic"
Job::struct{left,right:int}
calculate::proc(a,b:$T)->(sum,product:T){
    sum=a+b
    product=a*b
    return
}
main::proc(){
    jobs:=[]Job{{2,3}}
    rows:=basic.pmap(jobs,calculate,workers=1)
    defer delete(rows)
    if rows[0].sum!=5 || rows[0].product!=6 {panic("mapped result")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,13])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        self.assertIn('calculate',frame['name'])
        for expression,expected in [('a','2'),('b','3')]:
            value=client.request('evaluate',{'frameId':frame['id'],'expression':expression,'context':'watch'})
            self.assertEqual(value['result'],expected,value)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),13),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'rows.data[0].sum','context':'watch'})
        self.assertEqual(value['result'],'5',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_parallel_map_whole_struct_argument_keeps_source_fields(self):
        text='''package main
import "thor:basic"
Row::struct{x,y:int}
calculate::proc(row:$T)->int{
    total:=row.x+row.y
    return total
}
main::proc(){
    rows:=basic.pmap([]Row{{2,3}},calculate,workers=1)
    defer delete(rows)
    if rows[0]!=5{panic("whole argument")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,11])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'row.x','context':'watch'})
        self.assertEqual(value['result'],'2',value)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),11),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'rows.data[0]','context':'watch'})
        self.assertEqual(value['result'],'5',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_pure_parallel_map_permission_specialization_keeps_callback_locals(self):
        text='''package main
import "thor:basic"
allocate::proc(x:$T)->[]T{
    values:=make([]T,2)
    values[0]=x
    values[1]=x*2
    return values
}
compute::fn(x:i16)->i16{rows:=basic.pmap([]i16{x},allocate,workers=1);defer delete(rows);defer delete(rows[0]);return rows[0][1]}
main::proc(){n:i16=3;if compute(n)!=6{panic("mapping")}}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[7])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),7),frame)
        for expression,expected in [('x','3'),('values.data[0]','3')]:
            value=client.request('evaluate',{'frameId':frame['id'],'expression':expression,'context':'watch'})
            self.assertEqual(value['result'],expected,value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_parallel_map_runtime_callback_keeps_source_breakpoint(self):
        text='''package main
import "thor:basic"
Row::struct{x,y:int}
calculate::proc(row:Row)->int{
    total:=row.x+row.y
    return total
}
main::proc(){
    callback:proc(Row)->int=calculate;rows:=basic.pmap([]Row{{2,3}},callback,workers=1)
    defer delete(rows)
    if rows[0]!=5{panic("runtime callback")}
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5,11])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),5),frame)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'row.x','context':'watch'})
        self.assertEqual(value['result'],'2',value)
        client.request('continue',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),11),frame)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def build(self, text, files=None, *, vet=False):
        temporary = tempfile.TemporaryDirectory(prefix='thor-dap-')
        self.addCleanup(cleanup_debug_directory,temporary)
        directory = Path(temporary.name).resolve()
        source = directory/'main.thor'
        source.write_text(text)
        for name, content in (files or {}).items():
            file=directory/name
            file.parent.mkdir(parents=True,exist_ok=True)
            file.write_text(content)
        if vet:
            corrected=subprocess.run([str(THOR),'vet',str(directory),'--apply'],capture_output=True,text=True,timeout=90)
            self.assertEqual(corrected.returncode,0,corrected.stdout+corrected.stderr)
        build = subprocess.run([str(THOR),'build',str(directory),'-debug','-o:none',
            '--output-dir',str(directory/'generated'),'-out:'+str(directory/('program.exe' if os.name=='nt' else 'program'))],capture_output=True,text=True,timeout=90)
        self.assertEqual(build.returncode,0,build.stdout+build.stderr)
        return directory,source

    def launch(self,directory,source,lines,*,verified=None):
        client=DAP(directory)
        self.addCleanup(client.close)
        client.request('initialize',{'adapterID':'thor','linesStartAt1':True,'columnsStartAt1':True,'pathFormat':'path',
            'supportsRunInTerminalRequest':False,'supportsVariableType':True})
        launch=client.send('launch',{'program':str(directory/('program.exe' if os.name=='nt' else 'program')),'cwd':str(directory),
            'manifest':str(directory/'generated/thor-manifest.json'),'terminal':'console'})
        client.event('initialized')
        bps=client.request('setBreakpoints',{'source':{'path':str(source)},'breakpoints':[line if isinstance(line,dict) else {'line':line} for line in lines]})
        expected = [True] * len(lines) if verified is None else verified
        self.assertEqual([bp['verified'] for bp in bps['breakpoints']],expected,bps)
        client.request('configurationDone')
        client.response(launch)
        return client

    def frame(self,client):
        stop=client.event('stopped')
        frames=client.request('stackTrace',{'threadId':stop['threadId']})['stackFrames']
        self.assertTrue(frames)
        self.assertNotIn('__thor_',json.dumps(frames))
        return stop['threadId'],frames[0]

    def test_conditional_contract_is_erased_and_returns_to_the_callers_source(self):
        text = """package main
@(contract={
    .take(data) if ok,
    .owns(dst, data) if ok,
})
put :: proc(dst: ^[]int, data: []int, accept: bool) -> (ok: bool) {
    if !accept { return false }
    dst^ = data
    return true
}
main :: proc() {
    saved: []int
    row := make([]int, 2)
    row[0] = 42
    ok := put(&saved, row, true)
    if ok {
        observed := saved[0]
        delete(saved)
        if observed != 42 { panic("transfer") }
    } else { delete(row) }
}
"""
        directory, source = self.build(text)
        client = self.launch(directory, source, [3, 8, 18], verified=[False, True, True])
        for line, expr, expected in [(8, 'data.data[0]', '42'), (18, 'observed', '42')]:
            thread, frame = self.frame(client)
            self.assertEqual((frame['source']['path'], frame['line']), (str(source), line))
            value = client.request('evaluate', {'frameId':frame['id'], 'expression':expr, 'context':'watch'})
            self.assertEqual(value['result'], expected, value)
            client.request('continue', {'threadId':thread})
        client.event('terminated')

    def test_partition_breakpoint_in_borrowed_callback_and_after_join(self):
        text = """package main
import w "thor:workers"
change :: proc(part: []int) {
    value := part[0] + 1
    part[0] = value
}
main :: proc() {
    xs := make([]int, 2)
    xs[0] = 41
    xs[1] = 41
    w.partition(xs, 2, change)
    total := xs[0] + xs[1]
    delete(xs)
    if total != 84 { panic("join") }
}
"""
        directory, source = self.build(text)
        client = self.launch(directory, source, [5, 13])
        thread, frame = self.frame(client)
        self.assertEqual((frame['source']['path'], frame['line']), (str(source), 5))
        value = client.request('evaluate', {'frameId':frame['id'], 'expression':'value', 'context':'watch'})
        self.assertEqual(value['result'], '42', value)
        # A second lane can reach the same source line. Continue until
        # the parent passes the synchronous join.
        for _ in range(2):
            client.request('continue', {'threadId':thread})
            thread, frame = self.frame(client)
            if frame['line'] != 5:
                break
        self.assertEqual((frame['source']['path'], frame['line']), (str(source), 13))
        total = client.request('evaluate', {'frameId':frame['id'], 'expression':'total', 'context':'watch'})
        self.assertEqual(total['result'], '84', total)
        client.request('continue', {'threadId':thread})
        client.event('terminated')

    def test_breakpoint_and_step_over_original_thor_lines(self):
        text='''package main
main :: proc() {
    values := [10, 20, 30]
    selector := 2
    chosen := switch selector {
        case 1: values[0]
        case: values[-1]
    }
    total := chosen + 5
    assert(total == 35)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[4])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(source),4),frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],5,frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],9,frame)
        scopes=client.request('scopes',{'frameId':frame['id']})['scopes']
        variables=[v for scope in scopes if not scope['expensive'] for v in client.request('variables',{'variablesReference':scope['variablesReference']})['variables']]
        self.assertTrue(any(v['name']=='chosen' and v['value']=='30' for v in variables),variables)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_step_into_user_call_inside_switch_and_inspect_helper_locals(self):
        text='''package main
twice :: proc(value:int) -> int {
    doubled := value * 2
    return doubled
}
main :: proc() {
    values := [2,4,6]
    selected := switch values[-1] {
        case 6: twice(values[-1])
        case: 0
    }
    assert(selected == 12)
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[8])
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],8,frame)
        observed=[]
        for _ in range(12):
            client.request('stepIn',{'threadId':thread})
            thread,frame=self.frame(client)
            observed.append(frame['line'])
            if frame['line']==3:
                break
        self.assertEqual(frame['line'],3,(observed,frame))
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'value','context':'watch'})
        self.assertEqual(value['result'],'6',value)
        client.request('stepOut',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertIn(frame['line'],[9,12],frame)
        outer=client.request('evaluate',{'frameId':frame['id'],'expression':'values[0]','context':'watch'})
        self.assertEqual(outer['result'],'2',outer)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_switch_arm_breakpoint_reports_original_source_and_outer_variables(self):
        text='''package main
main :: proc() {
    values := [3,6,9]
    selected := switch values[-1] {
        case 9: values[0]+1
        case: 0
    }
    text := f"selected {selected}"
    defer delete(text)
    assert(text=="selected 4")
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[5])
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],5,frame)
        self.assertEqual(frame['source']['path'],str(source))
        scopes=client.request('scopes',{'frameId':frame['id']})['scopes']
        variables=[v for scope in scopes if not scope['expensive'] for v in client.request('variables',{'variablesReference':scope['variablesReference']})['variables']]
        self.assertTrue(any(v['name']=='values' for v in variables),variables)
        self.assertFalse(any(v['name'].startswith('__thor_') for v in variables),variables)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],8,frame)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],10,frame) # defer registration emits no instruction here
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_allocated_fn_body_has_original_name_and_runtime_breakpoint(self):
        text='''package main
render :: fn(n:int) -> string {
    text := f"hello {n}"
    return text
}
main :: proc() {
    result := render(7)
    defer delete(result)
    assert(result=="hello 7")
}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[3])
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],3,frame)
        self.assertIn('render',frame['name'])
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'n','context':'watch'})
        self.assertEqual(value['result'],'7')
        scopes=client.request('scopes',{'frameId':frame['id']})
        visible=[]
        for scope in scopes['scopes']:
            variables=client.request('variables',{'variablesReference':scope['variablesReference']})
            visible.extend(variable['value'] for variable in variables['variables'] if variable['name']=='n')
        self.assertTrue(visible,scopes)
        self.assertTrue(all(value=='7' for value in visible),visible)
        client.request('next',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],4,frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_native_import_breakpoint_and_step_back_to_thor(self):
        directory,source=self.build('''package main
import "library"
main::proc(){
    value:=library.work(4)
    assert(value==12)
}
''',{'library/native.odin':'''package library
work::proc(value:int)->int {
    result:=value*3
    return result
}
'''})
        imported=directory/'library/native.odin'
        client=self.launch(directory,imported,[3])
        thread,frame=self.frame(client)
        self.assertEqual((frame['source']['path'],frame['line']),(str(imported),3))
        client.request('stepOut',{'threadId':thread})
        thread,frame=self.frame(client)
        self.assertEqual(frame['source']['path'],str(source),frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_conditional_loop_breakpoint_and_variable_edit(self):
        directory,source=self.build('''package main
main::proc(){
    total:=0
    for i:=0;i<3;i+=1 {
        total+=i
    }
    assert(total==5)
}
''')
        client=self.launch(directory,source,[{'line':5,'condition':'i == 1'}])
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],5)
        scopes=client.request('scopes',{'frameId':frame['id']})['scopes']
        scope=next(scope for scope in scopes if not scope['expensive'] and any(v['name']=='total'
            for v in client.request('variables',{'variablesReference':scope['variablesReference']})['variables']))
        client.request('setVariable',{'variablesReference':scope['variablesReference'],'name':'total','value':'2'})
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'total','context':'watch'})
        self.assertEqual(value['result'],'2')
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_no_breakpoint_on_compile_time_declaration_or_inactive_branch(self):
        directory,source=self.build('''package main
double::fn(n:int)->int{return n*2}
SIZE::#run double(3)
main::proc(){
    data:[SIZE]int
    when false {
        missing()
    }
    data[0] = SIZE
    if data[0] != 6 {panic("compile-time size")}
}
''')
        client=self.launch(directory,source,[3,7,9],verified=[False,False,True])
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],9,frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_helper_condition_and_edit_use_original_variable_names(self):
        directory,source=self.build('''package main
main::proc(){
    selector:=9
    chosen:=switch selector {
        case 9: selector+1
        case: 0
    }
    assert(chosen==11)
}
''')
        client=self.launch(directory,source,[{'line':5,'condition':'selector == 9'}])
        thread,frame=self.frame(client)
        self.assertEqual(frame['line'],5,frame)
        scopes=client.request('scopes',{'frameId':frame['id']})['scopes']
        client.request('setVariable',{'variablesReference':scopes[0]['variablesReference'],'name':'selector','value':'10'})
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'selector','context':'watch'})
        self.assertEqual(value['result'],'10')
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_owned_fn_argument_fallback_preserves_shadowing_locals(self):
        text='''package main
render::fn(n:int)->string{
    {
        n:=42
        text:=f"value {n}"
        return text
    }
}
main::proc(){result:=render(7);defer delete(result);if result!="value 42"{panic("shadowed argument")}}
'''
        directory,source=self.build(text)
        client=self.launch(directory,source,[6])
        thread,frame=self.frame(client)
        value=client.request('evaluate',{'frameId':frame['id'],'expression':'n','context':'watch'})
        self.assertEqual(value['result'],'42',value)
        client.request('continue',{'threadId':thread});client.event('terminated')

    def test_unicode_inline_breakpoint_uses_utf16_editor_columns(self):
        text='''package main
main::proc(){
    _="😀"; marker:=7
    assert(marker==7)
}
'''
        directory,source=self.build(text)
        prefix=text.splitlines()[2].split('marker')[0]
        column=len(prefix.encode('utf-16-le'))//2+1
        client=self.launch(directory,source,[{'line':3,'column':column}])
        thread,frame=self.frame(client)
        self.assertEqual((frame['line'],frame['column']),(3,column),frame)
        client.request('continue',{'threadId':thread})
        client.event('terminated')

    def test_deep_stack_paging_counts_user_frames_after_mapping(self):
        directory,source=self.build('''package main
descend::proc(n:int)->int {
    if n==0 {
        return 0
    }
    return descend(n-1)+1
}
main::proc(){assert(descend(130)==130)}
''')
        client=self.launch(directory,source,[4])
        stop=client.event('stopped')
        all_frames=client.request('stackTrace',{'threadId':stop['threadId']})
        self.assertGreaterEqual(all_frames['totalFrames'],132)
        page=client.request('stackTrace',{'threadId':stop['threadId'],'startFrame':110,'levels':10})
        self.assertEqual(len(page['stackFrames']),10)
        self.assertTrue(all('descend' in frame['name'] for frame in page['stackFrames']))
        self.assertEqual(page['totalFrames'],all_frames['totalFrames'])
        client.request('continue',{'threadId':stop['threadId']})
        client.event('terminated')


if __name__ == '__main__':
    unittest.main()
