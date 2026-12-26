"""Compare the actual Rust decoder with the executable Lean definitions.

Run with LEAN_PATH pointing to the compiled Phase 3 modules. Both probes
run in one temporary directory. The Lean JSON library encodes *answers*
only. The input to the model is each raw byte, including invalid UTF-8.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
RUST = r'''
#![allow(dead_code)]
#[path = SOURCE]
mod compiler_output;
use serde_json::{Value, json};

fn main() {
    let cases: Vec<(Vec<u8>, bool, bool)> = serde_json::from_reader(std::io::stdin()).unwrap();
    for (raw, ok, report) in cases {
        let packet = compiler_output::decode(&raw, ok, report);
        let rows: Vec<_> = packet["errors"].as_array().unwrap().iter().map(|r| {
            let messages: Vec<_> = r["msgs"].as_array().into_iter().flatten()
                .map(|item| item.as_str().unwrap_or("")).collect();
            json!([r["type"].as_str().unwrap_or(""), r["pos"]["file"].as_str(),
                  r["pos"]["offset"].as_u64(), messages])
        }).collect();
        let source = compiler_output::has_source_errors(&packet);
        let retry = compiler_output::generic_module_collision(&packet);
        println!("{}", json!([rows,packet["information"].as_str(),source,retry]));
    }
}
'''
LEAN = r'''
import P3OutputDecode
import Lean.Data.Json
open Production.Delivery.Child Lean

def encode (r : Row) : Json :=
  .arr #[toJson r.kind, toJson r.file, toJson r.offset, toJson r.messages]

def comparePackets : IO Unit := do
  let input ← IO.FS.Handle.mk "cases.txt" .read
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (ok::report::raw) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad test vector")
    let packet := Output.decode raw (ok == 1) (report == 1)
    let items := Output.rows packet
    let info := (packet.field "information").text
    IO.println (Json.arr #[toJson (items.map encode), toJson info,
        toJson (items.any Row.located), toJson (collision items)]).compress

#eval comparePackets
'''


def samples():
    obj = b'{"errors":[{"type":"error","pos":{"file":"x.odin","offset":7},"msgs":["bad"]}]}'
    clash = b'{"errors":[{"msgs":[false,"duplicate symbol a::f:proc()"]}]}'
    yield from (b'', b' ', b' tool \r\n', b'{"errors":[]}', b'{}', obj, clash, obj+clash,
                b'{"errors":[{"type":"error","pos":{"file":""}}]}'+clash,
                b'{"errors":[{"type":"warning","pos":{"file":"x"}}]}'+clash,
                b'{"errors":["x"],"errors":[],"information":"test"}',
                b'{"errors":false,"nested":'+obj+b'}', b'{"errors":[],"errors":null}',
                b'Error(031): x.obj: relocating against symbol that is in a removed section '
                b'(symbol: .rdata, reloc-section: .text 8)', b'duplicate symbol\nx::x:proc(',
                b'\xe2\x80\x83duplicate symbol a::x:proc()\x0d\x0a',
                b'{"errors":[{}],"information":22}', b'\x00\x1f\x7f', b'{{'+clash+b'..',
                b'{"errors":[{"msgs":[null,"x"]}]}', b'\xef\xbb\xbf'+obj)
    for piece in (b'{', b'}', b'\x80', b'\xff', b'\xf0\x9f\x92', b'\xf0\x8f\x8f\x8f',
                  b'\xed\xa0\x80', b'\xe2\x82', b'\xc2', b'\xc0\x80', b'\xf4\x90\x80\x80',
                  b'\xf0\x90\x80\x80', '◈ 🐣'.encode(), b'\0', b'\t', b'\\"', b'\\u0000',
                  b'\\ud83d\\uDD39', b'\\ud800', b'\\uffff', b'\\uDC00', b'\\q', b'\\',
                  b'\\b\\f\\/\\\\\\n\\r\\t', b'\\u00fG'):
        yield piece + obj + piece
        yield b'{"errors":[{"msgs":["' + piece + b'"]}]}' + clash
    for token in ('0', '-0', '00', '00.1', '+1', '2e0', '0.1', '1.0', '-1', '1.E3',
                  '1e9999', '-1e-9999', '0e9999999999', '0.1e+003', '0x20', '1e',
                  str(2**64-1), str(2**64), str(2**1024-2**970-1), str(2**1024-2**970)):
        yield obj.replace(b':7}', b':'+token.encode()+b'}')
    for depth in (123, 124, 125, 126, 127, 128):
        yield b'{"errors":[' + b'['*depth + b'null' + b']'*depth + b']}'


def actual_odin(work):
    src = work/'sample.odin'
    for body in ('missing_symbol()', 'if true { x := 1 }', 'x := "λ"; x = 1'):
        src.write_text('package main\nmain :: proc() { '+body+' }\n')
        result = subprocess.run(['odin', 'check', str(src), '-file', '-json-errors'],
                                cwd=work, capture_output=True, timeout=30)
        if result.returncode == 0 or not json.loads(result.stderr)['errors']:
            raise ValueError('expected an Odin diagnostic for '+body)
        yield result.stderr
        yield b'Checking...\n' + result.stderr + b' done\n'


def probe(work, argv, inputs):
    proc = subprocess.run(argv, input=inputs, text=True, capture_output=True, cwd=work, timeout=180)
    if proc.returncode:
        raise RuntimeError(proc.stdout+proc.stderr)
    return [json.loads(line) for line in proc.stdout.split('\n') if line]


def compare(include_odin):
    with tempfile.TemporaryDirectory(prefix='thor-packets-') as temp:
        work = Path(temp)
        vectors = list(samples())
        if include_odin:
            vectors.extend(actual_odin(work))
        cases = [(list(raw), ok, report) for raw in vectors
                 for ok in (True, False) for report in (True, False)]
        locked = (ROOT/'rust/Cargo.lock').read_text()
        version = re.search(r'name = "serde_json"\nversion = "([^"]+)"', locked)[1]
        (work/'Cargo.toml').write_text(
            '[workspace]\n[package]\nname="packet-probe"\nversion="0.1.0"\nedition="2021"\n'
            '[dependencies]\nserde_json = {version="='+version+'",features=["float_roundtrip","raw_value"]}\n')
        (work/'src').mkdir()
        source = str(ROOT/'rust/src/compiler_output.rs')
        (work/'src/main.rs').write_text(RUST.replace('SOURCE', json.dumps(source, ensure_ascii=False)))
        rust = probe(work, ['cargo', 'run', '--offline', '--quiet', '--target-dir', str(work/'target')],
                     json.dumps(cases))
        (work/'Compare.lean').write_text(LEAN)
        inputs = ''.join(' '.join(map(str, [int(ok), int(report), *raw]))+'\n'
                         for raw, ok, report in cases)
        (work/'cases.txt').write_text(inputs)
        lean = probe(work, ['lean', 'Compare.lean'], '')
        if len(lean) != len(cases) or len(rust) != len(cases):
            raise ValueError(f'expected {len(cases)} rows, got {len(lean)} and {len(rust)}')
        for i, (a, b) in enumerate(zip(lean, rust)):
            if a != b:
                raw, ok, report = cases[i]
                raise ValueError(f'case {i} {bytes(raw)!r} {ok=} {report=}\nLean {a!r}\nRust {b!r}')
        print(f'{len(cases)} matching decodes across {len(vectors)} byte streams, '
              f'success/failure and reporting on/off, Odin samples included = {include_odin}')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--with-odin', action='store_true')
    args = cli.parse_args()
    compare(args.with_odin)
