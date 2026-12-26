"""B1. Parsed rows, source roles and choices before semantic dispatch."""
from copy import deepcopy
import unittest

from tests import test_translation_parser as parser
from tests.test_translation_frontend import modules
from tools.check_vet_source import kernel


SOURCES = (
    'package main\n// two\n// lines\nf :: fn(x: int) -> int { x**2 }\n',
    'package main\nmain :: proc(){ o->dispatch(2) }\n',
    'package main\nwhen false { a :: 1 } else { a :: 2 }\n',
    'package main\nget :: proc(x: Box) { switch v in x { case int: return } }\n',
    'package main\nA :: enum int { A, B=5, C }\n',
    'package main\nmain :: proc(){ x :> 2; y := x when true else 3 }\n',
    'package main\nmain :: proc(){ x := #run fib(5); y := f"{x}" }\n',
    'package main\nmain :: proc(){ a,b := **data; a **= b }\n',
)


def changed(packet):
    """Keep the file and row count stable whenever possible."""
    nodes = packet['nodes']
    for i, node in enumerate(nodes):
        if node['kind'] == 'Declaration':
            for action in ('delete', 'duplicate'):
                bad = deepcopy(packet)
                if action == 'delete':
                    del bad['nodes'][i]
                else:
                    bad['nodes'].insert(i, deepcopy(node))
                yield bad
            break
    for i, node in enumerate(nodes):
        if node['kind'] == 'When':
            bad = deepcopy(packet)
            roles = bad['nodes'][i]['roles']
            roles['body'], roles['else'] = roles['else'], roles['body']
            yield bad
        if node['op'] == '**':
            bad = deepcopy(packet)
            bad['nodes'][i]['kind'] = 'Unary' if node['kind'] == 'Binary' else 'Binary'
            yield bad
        if node['kind'] == 'Other':
            bad = deepcopy(packet)
            bad['nodes'][i]['op'] = 'break'
            yield bad
        if node['parent'] > 0 and node['start'] == nodes[node['parent']]['start']:
            bad = deepcopy(packet)
            bad['nodes'][i]['parent'] = 0
            yield bad
    if packet['features']:
        bad = deepcopy(packet)
        bad['features'].pop()
        yield bad


class Occurrences(unittest.TestCase):
    setUp = parser.Native.setUp
    setUpClass = classmethod(parser.Native.setUpClass.__func__)
    parse = parser.Native.parse

    def test_source_and_mutations(self):
        test = (parser.frames.base.ROOT/'tests/translation_occurrences.lean').read_text(encoding="utf8")
        program = [test, 'open OccurrenceTests ThorOccurrenceProject',
                   'set_option maxRecDepth 24000', 'set_option maxHeartbeats 12000000']
        for i, src in enumerate(SOURCES):
            packet = self.parse(src)
            self.assertFalse(packet['diagnostics'], src)
            correct = parser.packet_literal(packet)
            program += [f'def input{i} : List Nat := {list(src.encode())}',
                        f'def answer{i} := (ThorSemanticScope.readFile "main.thor" input{i}).map Prod.fst',
                        f'def expected{i} : ThorFrontParse.Packet := {correct}',
                        f'#guard answer{i} == some expected{i}']
            for bad in changed(packet):
                literal = parser.packet_literal(bad)
                self.assertNotEqual(literal, correct)
                program.append(f'#guard answer{i} != some ({literal} : ThorFrontParse.Packet)')
        with kernel(tuple(modules('ThorOccurrenceReceipt'))) as (lean, source):
            source.write_text('\n'.join(program)+'\n')
            lean(str(source))
