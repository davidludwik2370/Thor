#!/usr/bin/env python3
"""Observe the pilot file or package immediately before running real Odin."""
import json
import os
from pathlib import Path
import sys


def main():
    args = sys.argv[1:]
    if args[:1] == ['build'] and any(arg.startswith('-collection:__thor_project=') for arg in args):
        root = Path(os.environ['THOR_INDEX_SNAPSHOT'])
        root.mkdir()
        (root/'args.json').write_text(json.dumps(args))
        if '-file' in args:
            target = Path(args[1])
        else:
            target, = Path(args[1]).glob('*.odin')
        (root/target.name).write_bytes(target.read_bytes())
        if '-file' not in args:
            prefix = '-collection:__thor_runtime='
            runtime, = (Path(a[len(prefix):]) for a in args if a.startswith(prefix))
            sequence, = (runtime/'sequence').glob('*.odin')
            (root/sequence.name).write_bytes(sequence.read_bytes())
    odin = os.environ['THOR_INDEX_ODIN']
    os.execv(odin, [odin, *args])


if __name__ == '__main__':
    main()
