"""Local parser completeness witnesses. Run from the repo with Python 3.11+."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from inventory import inventory
from tests.test_translation_parser import packet_literal
from tests.test_translation_frontend import modules
from tools.check_vet_source import kernel

# These controls and gap witnesses also run as ordinary Odin programs.
BOTH = {"control", "record", "enum-base", "soa", "simd", "by-ptr", "type-assert-flag",
        "reverse", "label", "fallthrough", "unroll", "union", "named-return", "variadic",
        "type-assert", "matrix"}

HEADER = """import ThorFrontGrammar
open ThorInput ThorFrontParse
set_option maxRecDepth 16000
def classify (odin : Bool) (src : Bytes) (packet : Packet) (d : ThorFrontGrammar.Details) : String := Id.run do
  if (ThorFrontLex.scan src 0).isNone then return "no-scan"
  let some tree := derive src | return "no-parse"
  let some p := forFile "main.thor" odin src | return "dialect"

  if p != packet then return "different-packet"
  if ThorFrontGrammar.details src tree != some d then return "different-positions"
  return "match"
"""

def positions(packet):
    fields = []
    for key in ('comments','do_tokens','immutables','scoped','auto_parameters','mut_parameters','ro_parameters'):
        entries = [f"({','.join(map(str, row))})" for row in packet[key]]
        fields.append('[' + ','.join(entries) + ']')
    return '⟨' + ','.join(fields) + '⟩'


def compare(parser, folder, run, script):
    cases = json.loads((HERE/'cases.json').read_text())
    keys = []
    lines = []
    source = folder / 'main.thor'
    for name, pair in cases.items():
        decls, body = ('',pair) if isinstance(pair,str) else pair
        raw = ('package main\n'+decls+'\nmain :: proc() {\n'+body+'\n}\n').encode()
        source.write_bytes(raw)
        check = subprocess.run(['thor','check','.'],cwd=folder,capture_output=True,timeout=90)
        if check.returncode:
            raise RuntimeError(f'{name} failed thor check: {check.stderr[:400]}')
        for odin in ([False, True] if name in BOTH else [False]):
            if odin:
                sibling = folder.parent / 'main.odin'
                sibling.write_bytes(raw)
                subprocess.run(['odin','check',sibling,'-file'],check=True,timeout=60)
            flags = ['--odin'] if odin else []
            native = subprocess.run([parser,source,*flags],capture_output=True,timeout=30)
            packet = json.loads(native.stdout)
            if native.returncode or packet.get('diagnostics') or packet.get('errors'):
                raise RuntimeError(f'{name} is not a clean comparison input: {native.stdout[:400]}')
            keys.append(('odin/' if odin else 'thor/') + name)
            lines.append(f'#eval classify {str(odin).lower()} {list(raw)} '
                         f'({packet_literal(packet)}) {positions(packet)}')
    script.write_text(HEADER+'\n'.join(lines)+'\n')
    answers = [json.loads(line) for line in run(str(script)).splitlines()]
    return dict(zip(keys, answers, strict=True))


def main():
    with tempfile.TemporaryDirectory(prefix='thor-model-audit-') as td:
        tmp = Path(td)
        folder = tmp / 'sample'
        folder.mkdir()
        parser = tmp / 'parser'
        subprocess.run(['odin','build',ROOT/'frontend','-custom-attribute:synchronizes',
                        '-out:'+str(parser)],check=True,timeout=180)
        with kernel(modules('ThorLocalSource')) as (run,script):
            run(str(HERE / 'Gap.lean'))
            run(str(ROOT / 'tests/translation_local_source.lean'))
            # Check the source-indexed names against Lean's elaborated environment.
            rows = run(str(HERE / 'Constructors.lean')).splitlines()
            names = {}
            for row in rows:
                parent, children = row.split(' [')
                key = parent.split('.')[-1]
                if key in names:
                    raise ValueError(f'Duplicate grammar family {key}')
                names[key] = [c.split('.')[-1] for c in children[:-1].split(', ')]
            if names != inventory()['grammar_constructors']:
                raise ValueError('Lean and syntax inventory disagree')
            result = compare(parser,folder,run,script)
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
