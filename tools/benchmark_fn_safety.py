#!/usr/bin/env python3
"""Paired mandatory fn safety build costs, using disposable cold/warm caches.

Cold means an empty compiler data cache, with the installed frontend already
available. OS caches are left alone. No project sources or executable outputs
are overwritten. Compiler and benchmark outputs must be outside source projects.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def command(compiler, source, mode, cache, output):
    return [str(compiler), 'build', str(source), '--fn-safety='+mode,
            '--cache-dir', str(cache), '--output-dir', str(output/'generated'),
            '-out:'+str(output/('program.exe' if os.name=='nt' else 'program')),
            '-thread-count:1', '-json-errors']


def invoke(compiler, source, mode, cache, output, profile=None):
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env.pop('THOR_PROFILE', None)
    # Each release executable discovers the frontend and runtime in its own
    # checkout. A developer's installed THOR_ROOT would mix the two revisions.
    env.pop('THOR_ROOT', None)
    # SDK and runtime syntax lookups use the shared cache root even when the
    # project has --cache-dir. Give both revisions the same cache conditions.
    env['THOR_CACHE_DIR'] = str(cache)
    if profile is not None:
        env['THOR_PROFILE'] = str(profile)
    start = time.perf_counter()
    result = subprocess.run(command(compiler, source, mode, cache, output),
                            capture_output=True, text=True, env=env, timeout=180)
    elapsed = time.perf_counter()-start
    if result.returncode:
        raise RuntimeError(f'{source.name} ({mode}) failed: {result.stderr[-6000:]}')
    return elapsed, json.loads(result.stderr) if result.stderr.strip() else {'errors': []}


def interval(values):
    rng = random.Random(0)
    samples = sorted(statistics.median(rng.choices(values, k=len(values))) for _ in range(2000))
    return [samples[49], samples[1949]]


def measure(compiler, source, directory, repeats, baseline_compiler=None):
    if baseline_compiler is None:
        raise ValueError('Supply the release compiler from before mandatory fn checks')
    result = {}
    compilers={'off':baseline_compiler,'strict':compiler}
    caches = {mode: directory/('warm-'+mode) for mode in ('off', 'strict')}
    outputs = {mode: directory/('output-'+mode) for mode in ('off', 'strict')}
    for mode in caches:
        invoke(compilers[mode], source, mode, caches[mode], outputs[mode])
    for temperature in ('cold', 'warm'):
        pairs = []
        for repeat in range(repeats):
            pair = {}
            order = ('off', 'strict') if repeat % 2 == 0 else ('strict', 'off')
            for mode in order:
                if temperature == 'cold':
                    with tempfile.TemporaryDirectory(prefix='cold-', dir=directory) as cache:
                        seconds, _ = invoke(compilers[mode], source, mode, Path(cache), outputs[mode])
                else:
                    seconds, _ = invoke(compilers[mode], source, mode, caches[mode], outputs[mode])
                pair[mode] = seconds
            pair['overhead_percent'] = 100*(pair['strict']/pair['off']-1)
            pair['extra_ms'] = 1000*(pair['strict']-pair['off'])
            pairs.append(pair)
        ratios = [pair['overhead_percent'] for pair in pairs]
        result[temperature] = {
            'off_median_seconds': statistics.median(p['off'] for p in pairs),
            'strict_median_seconds': statistics.median(p['strict'] for p in pairs),
            'paired_overhead_percent': statistics.median(ratios),
            'paired_extra_ms': statistics.median(p['extra_ms'] for p in pairs),
            'bootstrap_95_percent_interval': interval(ratios),
            'median_within_5_percent': statistics.median(ratios) <= 5,
            'pairs': pairs,
        }
    profile = directory/'profile.json'
    _, diagnostics = invoke(compiler, source, 'strict', caches['strict'], outputs['strict'], profile)
    data = json.loads(profile.read_text())
    # Report warm cache behavior for both revisions. A parser process here
    # means a source needed parsing despite the workload's previous builds.
    baseline_profile = directory/'baseline-profile.json'
    invoke(baseline_compiler, source, 'off', caches['off'], outputs['off'], baseline_profile)
    result['warm_parser'] = {
        mode: {k: info.get('counters', {}).get('parser.'+k, 0)
               for k in ('source_requests', 'syntax_cache_hits', 'processes')}
        for mode, info in (('off', json.loads(baseline_profile.read_text())), ('strict', data))
    }
    result['analysis'] = {
        'seconds': data.get('stages', {}).get('analysis.fn_safety', {}).get('inclusive_seconds', 0),
        'passes': data.get('stages', {}).get('analysis.fn_safety', {}).get('calls', 0),
        'counters': {k:v for k,v in data.get('counters', {}).items() if k.startswith('fn_safety.')},
        'gaps': [{'file': Path(d['pos']['file']).name, 'line': d['pos']['line'], 'message': d['msgs'][0]}
                 for d in diagnostics['errors'] if d.get('code')=='thor/fn-safety-unverified'],
    }
    return result


def contract_sources():
    contracts = {
        'managed_numbers': ('', 'f{index}::fn(n:int)->int{{x:=Integer(n);y:=x*x+1;ok:=y>x;delete(x);delete(y);if ok{{return 1}};return 0}}\n'),
        'growth_contracts': ('', 'f{index}::fn(n:int)->int{{xs:=make([dynamic]int,1,4);xs[0]=n;view:=xs[:];append(&xs,1);v:=view[0]+xs[1];reserve(&xs,16);resize(&xs,6);v+=xs[5];delete(xs);return v}}\n'),
        'opaque_contracts': ('Box::struct{xs:[][]int}\nmake_box::fn()->Box{xs:=make([][]int,2);xs[0]=make([]int,1);xs[1]=make([]int,1);return Box{xs}}\n', 'f{index}::fn(n:int,cb:fn()->Box)->int{{box:=cb();a:=box.xs[0];b:=box.xs[1];delete(a);v:=b[0]+n;delete(b);delete(box.xs);return v}}\n'),
        'nullable_entries': ('Box::struct{cb:fn(int)->int}\nsquare::fn(x:int)->int{x*x}\napply::proc(b:Box,n:int)->int{if b.cb==nil{return 1};return b.cb(n)}\nread::proc(p:^int)->int{if p==nil{return 1};return p^}\n', 'f{index}::fn(n:int)->int{{b:Box;if n>0{{b.cb=square}};p:^int;empty:=read(p);q:=new(int);q^=n;v:=read(q);free(q);empty+v+apply(b,n)}}\n'),
        'cyclic_graphs': ('import "core:slice"\nNode::struct{next:^Node,xs:[]int}\n', 'f{index}::fn(n:int)->int{{p:=new(Node);p.next=p;p.xs=make([]int,1);p.xs[0]=n;rows:=make([]^Node,1);rows[0]=p;copied:=slice.clone(rows);v:=copied[0].next.xs[0];delete(p.xs);free(p);delete(rows);delete(copied);return v}}\n'),
    }
    sources = {}
    for name,(header,template) in contracts.items():
        source='package main\nimport "core:os"\n'+header
        source+=''.join(template.format(index=i) for i in range(24))
        source+='main::proc(){n:=len(os.args);total:=0;'
        source+=''.join(f'total+=f{i}(n'+(',make_box' if name=='opaque_contracts' else '')+');' for i in range(24))
        source+='if total<0{panic("total")}}\n'
        sources[name] = source
    return sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=ROOT/'rust/target/release/thor-rust')
    parser.add_argument('--baseline-compiler',type=Path,required=True,help='release executable from before mandatory fn checks')
    parser.add_argument('--baseline-revision', required=True, help='Git revision used to build the baseline executable')
    parser.add_argument('--project', action='append', default=[], metavar='NAME=PATH')
    parser.add_argument('--repeats', type=int, default=7)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.repeats < 3:
        parser.error('--repeats must be at least 3')
    compiler = args.compiler.resolve()
    if hashlib.sha256(compiler.read_bytes()).digest() == hashlib.sha256(args.baseline_compiler.read_bytes()).digest():
        parser.error('the baseline and candidate executables must come from distinct builds')
    projects = dict(item.split('=', 1) for item in args.project)
    projects = {name: Path(path).expanduser().resolve() for name,path in projects.items()}
    projects.setdefault('parallel', ROOT/'examples/parallel')
    results = {}
    with tempfile.TemporaryDirectory(prefix='thor-fast-fn-benchmark-') as temporary:
        base = Path(temporary)
        plain = base/'plain'; plain.mkdir()
        (plain/'main.thor').write_text('package main\nmain::proc(){v:=7;if v!=7{panic("value")}}\n')
        projects['plain'] = plain
        stress = base/'fn_stress'; stress.mkdir()
        source = 'package main\nimport "core:os"\n'
        for i in range(200):
            source += f'f{i}::fn(xs:[]int)->int{{alias:=xs[:];alias[0]+{i}}}\n'
        source += 'main::proc(){xs:=[len(os.args)];total:=0;'
        source += ''.join(f'total+=f{i}(xs[:]);' for i in range(200))
        source += 'if total<0{panic("total")}}\n'
        (stress/'main.thor').write_text(source)
        projects['fn_stress'] = stress
        owned = base/'owned_callbacks'; owned.mkdir()
        source = 'package main\nimport "core:os"\nimport "core:slice"\n'
        source += 'duplicate::fn(xs:[]$T)->[]T{slice.clone(xs)}\n'
        source += 'apply::fn(xs:[]int,callback:fn([]int)->[]int)->[]int{callback(xs)}\n'
        for i in range(40):
            source += f'f{i}::fn(xs:[]int)->int{{owned:=apply(xs,duplicate);alias:=owned[:];value:=alias[0]+{i};delete(owned);return value}}\n'
        source += 'main::proc(){xs:=[len(os.args)];total:=0;'
        source += ''.join(f'total+=f{i}(xs[:]);' for i in range(40))
        source += 'if total<0{panic("total")}}\n'
        (owned/'main.thor').write_text(source)
        projects['owned_callbacks'] = owned
        recursive = base/'recursive_readers'; recursive.mkdir()
        source = 'package main\nimport "core:os"\n'
        for i in range(32):
            source += f'r{i}::fn(xs:[]int,n:int)->int{{if n<=0{{return xs[0]}};r{i}(xs,n-1)+1}}\n'
        source += 'main::proc(){xs:=[1];n:=len(os.args);total:=0;'
        source += ''.join(f'total+=r{i}(xs[:],n);' for i in range(32))
        source += 'if total<0{panic("total")}}\n'
        (recursive/'main.thor').write_text(source)
        projects['recursive_readers'] = recursive
        heap = base/'heap_switch'; heap.mkdir()
        source = 'package main\nimport "core:os"\nBox::struct{rows:[]int,cb:fn(int)->int}\nsquare::fn(x:int)->int{x*x}\n'
        for i in range(32):
            source += f'h{i}::fn(n:int)->int{{rows:=make([]Box,2);xs:=make([]int,1);rows[0]=Box{{xs,square}};alias:=rows;cb:=alias[0].cb;v:=switch n{{case <0:cb(1);case:alias[0].rows[0]+{i}}};delete(xs);delete(rows);return v}}\n'
        source += 'main::proc(){n:=len(os.args);total:=0;'
        source += ''.join(f'total+=h{i}(n);' for i in range(32))
        source += 'if total<0{panic("total")}}\n'
        (heap/'main.thor').write_text(source)
        projects['heap_switch'] = heap
        for name,source in contract_sources().items():
            project=base/name; project.mkdir()
            (project/'main.thor').write_text(source)
            projects[name]=project
        for name,path in projects.items():
            try:
                with tempfile.TemporaryDirectory(prefix=name+'-', dir=base) as workspace:
                    results[name] = measure(compiler, path, Path(workspace), args.repeats, args.baseline_compiler.resolve())
            except (RuntimeError, subprocess.TimeoutExpired) as error:
                results[name] = {'error': str(error)}
                print(name, error, flush=True)
                continue
            print(name, {t:round(results[name][t]['paired_overhead_percent'],2) for t in ('cold','warm')}, flush=True)
    passed = all('error' not in result and all(result[t]['median_within_5_percent'] for t in ('cold', 'warm'))
                 for result in results.values())
    report = {
        'schema': 2, 'compiler_sha256': hashlib.sha256(compiler.read_bytes()).hexdigest(),
        'baseline_compiler_sha256':hashlib.sha256(args.baseline_compiler.read_bytes()).hexdigest(),
        'host': {'system': platform.system(), 'machine': platform.machine(), 'release': platform.release()},
        'method': {'paired_repeats': args.repeats, 'order': 'alternating off/strict',
                   'cold': 'empty temporary project and SDK caches; installed frontend and OS caches retained',
                   'warm': 'one warmup per mode, independent reusable temporary caches',
                   'runtime': 'each revision uses its own frontend, lowerer, and runtime',
                   'enabled_mode':'strict','baseline':'prior release compiler with the optional fn safety pass off', 'baseline_revision':args.baseline_revision,
                   'target_percent': 5, 'comptime': 'normal (default)', 'odin_workers': 1},
        'passed': passed, 'workloads': results,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    return 0 if passed else 1


if __name__=='__main__':
    raise SystemExit(main())
