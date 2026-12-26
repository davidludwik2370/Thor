"""Pin the identifier character classes for the independent Lean packet reader."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / 'proofs' / 'ThorFrontAlphabet.lean'
PROBE = '''package main
import "core:fmt"
import t "front:tokenizer"
main :: proc() {
    start, last := 0, 0
    for i in 0..<0x110001 {
        kind := 0
        if i < 0x110000 {
            if t.is_letter(rune(i)) {
                kind = 1
            } else if t.is_digit(rune(i)) {
                kind = 2
            }
        }
        if last != kind {
            if last != 0 { fmt.println(start, i-1, last) }
            last = kind
            start = i
        }
    }
}
'''


def intervals():
    with tempfile.TemporaryDirectory(prefix='thor-characters-') as work:
        source = Path(work) / 'characters.odin'
        source.write_text(PROBE, encoding='utf8')
        binary = Path(work) / ('letters.exe' if os.name == 'nt' else 'letters')
        result = subprocess.check_output([
            os.environ.get('THOR_ODIN', 'odin'), 'run', str(source), '-file',
            f'-collection:front={ROOT / "frontend"}', f'-out:{binary}',
            '-o:speed', '-disable-assert', '-no-bounds-check', '-no-type-assert',
        ], cwd=ROOT, text=True, timeout=120)
    return [tuple(map(int, line.split())) for line in result.splitlines()]


def tree(rows, indent='  '):
    if not rows:
        return '.empty'
    mid = len(rows) // 2
    lo, hi, kind = rows[mid]
    left = tree(rows[:mid], indent+' ')
    right = tree(rows[mid+1:], indent+' ')
    sep = '\n'+indent if len(rows) > 3 else ' '
    return f'(.node {lo} {hi} {kind}{sep}{left}{sep}{right})'


def render(rows):
    return '''-- Generated with python3 tools/translation_alphabet.py --write.
-- Closed code point intervals. 1 is a letter or underscore, 2 a digit.
namespace ThorFrontAlphabet

inductive Tree where
  | empty
  | node (lo hi kind : Nat) (left right : Tree)

def table : Tree :=
  ''' + tree(rows) + '''

end ThorFrontAlphabet
'''


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    generated = render(intervals())
    if args.write:
        TABLE.write_text(generated, encoding='utf8')
    elif TABLE.read_text(encoding='utf8') != generated:
        raise SystemExit('The identifier alphabet differs from the current Odin SDK')
