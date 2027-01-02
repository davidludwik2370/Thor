'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const crypto = require('node:crypto');
const {Framing,DebugMaps,ThorDebugAdapter} = require('../debug-adapter');

test('generated breakpoints use the recorded path and frames accept either directory spelling',async()=>{
    const root=fs.mkdtempSync(path.join(os.tmpdir(),'thor-map-alias-'));
    try {
        const real=path.join(root,'build'),alias=path.join(root,'linked build');
        fs.mkdirSync(real);
        fs.symlinkSync(real,alias,process.platform==='win32'?'junction':'dir');
        const original=path.join(root,'main.thor'),generated=path.join(alias,'main.odin');
        const text='package main\nmain :: proc() {}\n',length=Buffer.byteLength(text);
        fs.writeFileSync(original,text);
        fs.writeFileSync(generated,text);
        const manifest=path.join(real,'thor-manifest.json');
        fs.writeFileSync(manifest,JSON.stringify({debug_map_version:1,odin_flags:['-debug'],generated:['main.odin.map.json']}));
        fs.writeFileSync(generated+'.map.json',JSON.stringify({
            version:1,generated,generated_sha256:crypto.createHash('sha256').update(text).digest('hex'),
            sources:{[original]:text},segments:[[0,length,original,0,length,'Ident',true]],regions:[]
        }));
        const adapter=new ThorDebugAdapter({cwd:root});
        adapter.maps=new DebugMaps(manifest);
        const physical=fs.realpathSync(generated),requests=[];
        adapter.request=async(command,args)=>{
            requests.push([command,args.source.path,args.breakpoints.length]);
            return {breakpoints:args.breakpoints.map(bp=>({...bp,source:{path:physical},verified:true,id:1}))};
        };
        const source={path:original};
        const result=await adapter.setBreakpoints({source,breakpoints:[{line:2,column:1}]});
        assert.equal(result.breakpoints[0].verified,true);
        for(const file of [generated,physical]) {
            const point=adapter.maps.location(file,2,1);
            assert.equal(point.source.path,original);
            assert.equal(point.line,2);
        }
        await adapter.setBreakpoints({source,breakpoints:[]});
        assert.deepEqual(requests,[['setBreakpoints',generated,1],['setBreakpoints',generated,0]]);
    } finally {fs.rmSync(root,{recursive:true,force:true});}
});

function nativeAliasFixture(kind) {
    const directory=fs.mkdtempSync(path.join(os.tmpdir(),'thor-native-debug-alias-'));
    const runtime=path.join(directory,'runtime'),original=path.join(runtime,'format/code.odin');
    const generated=path.join(directory,'lib/runtime-view/format/code.odin');
    fs.mkdirSync(path.dirname(original),{recursive:true});fs.mkdirSync(path.dirname(generated),{recursive:true});
    fs.mkdirSync(path.join(runtime,'basic'));fs.writeFileSync(path.join(runtime,'basic/basic.thor'),'package basic\n');
    const text='package format\nwork::proc(){\n    value:=7 // 😀\n    _=value\n}\n';
    const prefix=kind==='prefixed'?'#+vet !tabs\n':'';
    fs.writeFileSync(original,text);
    if(kind==='hardlink')fs.linkSync(original,generated);else fs.writeFileSync(generated,prefix+text);
    const hash=bytes=>crypto.createHash('sha256').update(bytes).digest('hex');
    const alias={generated,original,offset:Buffer.byteLength(prefix),generated_sha256:hash(fs.readFileSync(generated)),original_sha256:hash(fs.readFileSync(original))};
    const data={debug_map_version:1,odin_flags:['-debug'],generated:[],debug_roots:[runtime],debug_aliases:[alias]};
    const manifest=path.join(directory,'thor-manifest.json');
    const save=()=>fs.writeFileSync(manifest,JSON.stringify(data));save();
    return {directory,runtime,original,generated,text,data,manifest,save};
}

test('copied and hard-linked native libraries retain source breakpoints and stepping privileges',async()=>{
    for(const kind of ['copy','hardlink','prefixed']) {
        const fixture=nativeAliasFixture(kind);
        try {
            const {runtime,original,generated,manifest}=fixture,maps=new DebugMaps(manifest),line=kind==='prefixed'?4:3;
            const point=maps.location(generated,line,1);
            assert.equal(point.source.path,original);assert.equal(point.line,3);assert.equal(point.column,5);
            const candidates=maps.candidates(original,3);
            assert.equal(candidates.length,1);assert.equal(path.relative(fs.realpathSync(candidates[0].file),fs.realpathSync(generated)),'');assert.equal(candidates[0].line,line);
            for(const fromLibrary of [false,true]) {
                const adapter=Object.create(ThorDebugAdapter.prototype),calls=[],events=[];
                adapter.maps=maps;adapter.frames=new Map();adapter.references=new Map();adapter.sourceAliases=new Map();
                adapter.step={command:'stepIn',args:{},count:0,start:{source:{path:fromLibrary?path.join(runtime,'basic/basic.thor'):path.join(fixture.directory,'app.thor')},line:7,name:'main::main'}};
                adapter.request=async command=>{calls.push(command);return {stackFrames:[{id:1,name:'format::work',source:{path:generated},line,column:1}]};};
                adapter.emit=event=>events.push(event);
                await adapter.stopped({body:{reason:'step',threadId:1}});
                assert.deepEqual(calls,fromLibrary?['stackTrace']:['stackTrace','stepOut']);
                assert.equal(events.length,fromLibrary?1:0);
            }
        } finally {fs.rmSync(fixture.directory,{recursive:true,force:true});}
    }
});

test('native library aliases reject changed sources, changed views and invalid identity mappings',()=>{
    const fixture=nativeAliasFixture('copy');
    try {
        const {original,generated,manifest,text,data,save}=fixture;
        fs.writeFileSync(original,text+'// edited\n');assert.throws(()=>new DebugMaps(manifest),/Source changed/);
        fs.writeFileSync(original,text);fs.writeFileSync(generated,text+'// edited\n');assert.throws(()=>new DebugMaps(manifest),/Generated source changed/);
        fs.writeFileSync(generated,text);
        for(const offset of [-1,0.5,Buffer.byteLength(text)+1,1]) {
            data.debug_aliases[0].offset=offset;save();assert.throws(()=>new DebugMaps(manifest),/Invalid native library alias/);
        }
    } finally {fs.rmSync(fixture.directory,{recursive:true,force:true});}
});

test('PDB disassembly labels use their own frame without losing source references',()=>{
    const adapter=Object.create(ThorDebugAdapter.prototype);
    adapter.frames=new Map();adapter.sourceAliases=new Map();
    adapter.maps={debugRoots:[],location:()=>undefined};
    const frames=adapter.mapFrames([{id:1,name:'invoke_main',line:166,
        source:{name:'@main::__thor_abcd_pure_validate',origin:'disassembly',sourceReference:1000}}]);
    assert.equal(frames[0].name,'invoke_main');
    assert.equal(frames[0].source.name,'@invoke_main');
    assert.equal(frames[0].source.sourceReference,1000);
});

test('parallel-map frames hide compiler input mode without hiding user parameter names',()=>{
    const adapter=Object.create(ThorDebugAdapter.prototype);
    adapter.frames=new Map();adapter.sourceAliases=new Map();
    const name='parallel::_pmap_values:proc(jobs:[]int,__thor_pmap_spread:$$false)->(:[]int)';
    const root=path.join(os.tmpdir(),'separate Thor installation','runtime');
    adapter.maps={debugRoots:[root],location:()=>undefined};
    const native=path.join(root,'parallel/pmap.thor');
    const frames=adapter.mapFrames([
        {id:1,name,line:1,source:{path:native}},
        {id:2,name,line:1,source:{path:path.join(os.tmpdir(),'pmap.thor')}}
    ]);
    assert.equal(frames[0].name,'parallel::_pmap_values:proc(jobs:[]int)->(:[]int)');
    assert.equal(frames[1].name,name);
});

test('statement stepping leaves source-less native routines and instruction stepping remains visible',async()=>{
    for (const granularity of ['statement','instruction']) {
        const adapter=Object.create(ThorDebugAdapter.prototype);
        adapter.step={command:'stepIn',args:{granularity},count:0,
            start:{source:{path:'/project/main.thor'},line:7}};
        adapter.maps={debugRoots:[]};
        adapter.references=new Map();
        adapter.frames=new Map([[1,{point:{internal:false},generated:false}]]);
        adapter.mapFrames=frames=>frames;
        const calls=[],events=[];
        adapter.request=async(command)=>{
            calls.push(command);
            return {stackFrames:[{id:1,line:4,name:'__memset_zva64',
                source:{name:'@__memset_zva64',sourceReference:1003}}]};
        };
        adapter.emit=message=>events.push(message);
        const message={body:{threadId:1,reason:'step'}};
        await adapter.stopped(message);
        assert.deepEqual(calls,granularity==='statement'?['stackTrace','stepOut']:['stackTrace']);
        assert.equal(events.length,granularity==='statement'?0:1);
    }
});

test('DAP framing preserves fragmented UTF-8 and coalesced messages',()=>{
    const received=[];
    const framing=new Framing(message=>received.push(message));
    const first={seq:1,type:'event',event:'output',body:{output:'é😀界'}};
    const second={seq:2,type:'response',request_seq:4,success:true};
    const bytes=Buffer.concat([Framing.encode(first),Framing.encode(second)]);
    for (const byte of bytes) framing.feed(Buffer.from([byte]));
    assert.deepEqual(received,[first,second]);
});

test('backend framing requires its private session token and rejects invalid lengths',()=>{
    const message=Framing.encode({seq:1,type:'event',event:'initialized'});
    assert.throws(()=>new Framing(()=>{},'private').feed(message),/authentication/);
    let accepted=false;
    new Framing(()=>accepted=true,'private').feed(Buffer.concat([Buffer.from('Auth-Token: private\r\n'),message]));
    assert.ok(accepted);
    assert.throws(()=>new Framing(()=>{}).feed(Buffer.from('Content-Length: -1\r\n\r\n')),/length/);
    assert.throws(()=>new Framing(()=>{}).feed(Buffer.from('Content-Length: 999999999\r\n\r\n')),/length/);
});

test('debug maps require a matching debug build and reject stale original text',()=>{
    const directory=fs.mkdtempSync(path.join(os.tmpdir(),'thor-debug-map-'));
    try {
        const original=path.join(directory,'main.thor'),generated=path.join(directory,'main.odin');
        const text='package main\nmain::proc(){_="😀"}\n',length=Buffer.byteLength(text);
        fs.writeFileSync(original,text);fs.writeFileSync(generated,text);
        fs.writeFileSync(generated+'.map.json',JSON.stringify({version:1,generated,sources:{[original]:text},
            generated_sha256:crypto.createHash('sha256').update(text).digest('hex'),
            segments:[[0,length,original,0,length,'source',true]],regions:[]}));
        const manifest=path.join(directory,'thor-manifest.json');
        const executable=path.join(directory,'program');fs.writeFileSync(executable,'native executable');
        const data={debug_map_version:1,odin_flags:['-debug','-o:none'],generated:['main.odin','main.odin.map.json'],
            debug_program:{path:executable,sha256:crypto.createHash('sha256').update('native executable').digest('hex')}};
        fs.writeFileSync(manifest,JSON.stringify(data));
        const maps=new DebugMaps(manifest);
        assert.equal(maps.originals.size,1);
        if(process.platform==='win32') {
            const lower=original.replace(/^[A-Z]:/,drive=>drive.toLowerCase());
            const upper=original.replace(/^[a-z]:/,drive=>drive.toUpperCase());
            assert.ok(maps.candidates(lower,2).length);
            assert.deepEqual(maps.candidates(lower,2),maps.candidates(upper,2));
            assert.deepEqual(maps.location(generated.replace(/^[a-z]:/i,drive=>drive.toLowerCase()),2),
                maps.location(generated.replace(/^[a-z]:/i,drive=>drive.toUpperCase()),2));
        }
        maps.verifyExecutable(executable);
        fs.writeFileSync(executable,'another build');
        assert.throws(()=>maps.verifyExecutable(executable),/does not match/);
        fs.writeFileSync(original,text+'// edited\n');
        assert.throws(()=>new DebugMaps(manifest),/Source changed/);
        fs.writeFileSync(original,text);
        fs.writeFileSync(generated,text+'// changed generated file\n');
        assert.throws(()=>new DebugMaps(manifest),/Generated source changed/);
        fs.writeFileSync(manifest,JSON.stringify({...data,odin_flags:[]}));
        assert.throws(()=>new DebugMaps(manifest),/Rebuild/);
    } finally {fs.rmSync(directory,{recursive:true,force:true});}
});

test('a native adapter exit before connecting settles initialize immediately', {timeout:2000}, async t=>{
    const cp=require('node:child_process');
    const {EventEmitter}=require('node:events');
    const {PassThrough}=require('node:stream');
    t.mock.method(cp,'spawn',()=>{
        const child=new EventEmitter();
        child.stdout=new PassThrough();child.stderr=new PassThrough();
        child.kill=()=>{};
        setImmediate(()=>child.emit('exit',19,null));
        return child;
    });
    const adapter=new ThorDebugAdapter({backend:'/test/codelldb',cwd:os.tmpdir()});
    t.after(()=>adapter.dispose());
    const messages=[];
    adapter.onDidSendMessage(message=>messages.push(message));
    await adapter.handleMessage({seq:1,type:'request',command:'initialize',arguments:{}});
    const response=messages.find(message=>message.type==='response'&&message.request_seq===1);
    assert.equal(response?.success,false,messages);
    assert.match(response.message,/CodeLLDB exited \(code 19\)/);
    assert.equal(adapter.pending.size,0);
});

test('cancelling before the native connection rejects the startup promise', {timeout:2000}, async t=>{
    const cp=require('node:child_process');
    const {EventEmitter}=require('node:events');
    const {PassThrough}=require('node:stream');
    let spawned;
    const ready=new Promise(resolve=>spawned=resolve);
    t.mock.method(cp,'spawn',()=>{
        const child=new EventEmitter();
        child.stdout=new PassThrough();child.stderr=new PassThrough();child.kill=()=>{};
        spawned();
        return child;
    });
    const adapter=new ThorDebugAdapter({backend:'/test/codelldb',cwd:os.tmpdir()});
    t.after(()=>adapter.dispose());
    const starting=adapter.start();
    const rejected=assert.rejects(starting,/Thor debug session closed/);
    await ready;
    await adapter.dispose();
    await rejected;
    assert.equal(adapter.rejectStarting,undefined);
});

test('a native spawn error fails initialize with its original message', {timeout:2000}, async t=>{
    const cp=require('node:child_process');
    const {EventEmitter}=require('node:events');
    const {PassThrough}=require('node:stream');
    t.mock.method(cp,'spawn',()=>{
        const child=new EventEmitter();
        child.stdout=new PassThrough();child.stderr=new PassThrough();child.kill=()=>{};
        setImmediate(()=>child.emit('error',new Error('test adapter unavailable')));
        return child;
    });
    const adapter=new ThorDebugAdapter({backend:'/test/codelldb',cwd:os.tmpdir()});
    t.after(()=>adapter.dispose());
    const starting=adapter.start();
    await assert.rejects(starting,/test adapter unavailable/);
});

test('disconnect during native startup succeeds and settles initialize', {timeout:2000}, async t=>{
    const cp=require('node:child_process');
    const {EventEmitter}=require('node:events');
    const {PassThrough}=require('node:stream');
    let spawned;
    const ready=new Promise(resolve=>spawned=resolve);
    t.mock.method(cp,'spawn',()=>{
        const child=new EventEmitter();
        child.stdout=new PassThrough();child.stderr=new PassThrough();child.kill=()=>{};
        spawned();
        return child;
    });
    const adapter=new ThorDebugAdapter({backend:'/test/codelldb',cwd:os.tmpdir()});
    t.after(()=>adapter.dispose());
    const messages=[];
    adapter.onDidSendMessage(message=>messages.push(message));
    const initialize=adapter.handleMessage({seq:1,type:'request',command:'initialize',arguments:{}});
    await ready;
    await adapter.handleMessage({seq:2,type:'request',command:'disconnect',arguments:{}});
    await initialize;
    assert.equal(messages.find(message=>message.type==='response'&&message.request_seq===2)?.success,true,messages);
    const response=messages.find(message=>message.type==='response'&&message.request_seq===1);
    assert.equal(response?.success,false,messages);
    assert.match(response.message,/Thor debug session closed/);
});

test('explicit library stops keep step-over and step-in within their runtime root',async()=>{
    const root=path.join(os.tmpdir(),'thor debugger runtime');
    const basic=path.join(root,'basic/basic.thor'),format=path.join(root,'format/format.odin');
    for(const command of ['next','stepIn','stepOut']) {
        for(const start of [basic,path.join(os.tmpdir(),'app/main.thor')]) {
            const adapter=Object.create(ThorDebugAdapter.prototype);
            adapter.step={command,args:{},count:0,start:{source:{path:start},name:'basic::print',line:50}};
            adapter.maps={debugRoots:[process.platform==='win32'?root.replace(/^[A-Z]:/,drive=>drive.toLowerCase()):root]};adapter.references=new Map();adapter.frames=new Map();
            adapter.mapFrames=frames=>{
                adapter.frames.set(1,{point:{internal:false},generated:false});return frames;
            };
            const calls=[],events=[];
            adapter.request=async request=>{
                calls.push(request);
                return {stackFrames:[{id:1,name:command==='stepIn'?'format::write_value':'basic::print',
                    source:{path:command==='stepIn'?format:basic},line:51}]};
            };
            adapter.emit=message=>events.push(message);
            await adapter.stopped({body:{reason:'step',threadId:7}});
            const skips=command==='stepOut'||start!==basic;
            assert.deepEqual(calls,skips?['stackTrace','stepOut']:['stackTrace']);
            assert.equal(events.length,skips?0:1);
        }
    }
});

test('unavailable pure-body arguments use the actual owner only after native argument checks',async()=>{
    for(const scenario of ['argument','local','non-scalar','owner-local','error','ordinary','other-helper','available','optimized','expression']) {
        const adapter=Object.create(ThorDebugAdapter.prototype);
        const frame={generated:scenario!=='ordinary',raw:{name:scenario==='other-helper'?'main::__thor_123abc_format_4_9':'main::render.__thor_f9c59e190ad0_pure_23_body-726-4c79e6557e8888ac'},base:{id:2}};
        const args={frameId:1,expression:scenario==='expression'?'side_effect()':'n',context:'watch'};
        const original={result:scenario==='available'?'0':scenario==='optimized'?'<optimized out>':'<variable not available>'};
        const calls=[];
        adapter.request=async(command,request)=>{
            calls.push(request);
            if(scenario==='error')throw new Error('metadata unavailable');
            if(request.expression.startsWith('/py '))return {result:scenario==='local'||scenario==='non-scalar'||scenario==='owner-local'&&request.frameId===2?'false':'true'};
            return {result:'7'};
        };
        const value=await adapter.owningArgument(frame,args,original);
        assert.equal(value.result,scenario==='argument'?'7':original.result,scenario);
        if(scenario==='argument') {
            assert.equal(calls.length,3);
            assert.deepEqual(calls.at(-1),{...args,frameId:2});
        } else if(['ordinary','other-helper','available','optimized','expression'].includes(scenario))assert.equal(calls.length,0,scenario);
        else assert.ok(calls.every(call=>call.expression.startsWith('/py ')),scenario);
    }
});

test('the merged variables pane applies the same checked scalar-argument projection',async()=>{
    const adapter=Object.create(ThorDebugAdapter.prototype);
    adapter.references=new Map([[70,[10,20]]]);adapter.referenceFrames=new Map([[70,1]]);
    adapter.frames=new Map([[1,{generated:true,raw:{name:'main::__thor_123abc_pure_23_body'},base:{id:2}}]]);
    const calls=[];
    adapter.request=async(command,args)=>{
        calls.push({command,args});
        if(command==='variables')return {variables:[{name:'n',value:args.variablesReference===10?'<variable not available>':'7',type:'long long',variablesReference:0}]};
        if(args.expression.startsWith('/py '))return {result:'true'};
        return {result:'7',type:'long long',variablesReference:0};
    };
    const body=await adapter.variables({variablesReference:70});
    assert.equal(body.variables.length,1);
    assert.equal(body.variables[0].value,'7');
    const projections=calls.filter(call=>call.command==='evaluate'&&!call.args.expression.startsWith('/py '));
    assert.equal(projections.length,1);
});
