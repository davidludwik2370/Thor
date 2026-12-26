"""Decode the fully unrolled Odin repetition helpers into ThorText sites.

No source or candidate plan is consulted. Validate every generated binding
and its operand references before compacting the private scaffolding. The
source reader independently determines count, scope, operands and identity.
"""

import re

if __package__:
    from .translation_sites import match
    from .program_accounting import Word
else:
    from translation_sites import match
    from program_accounting import Word

BASE = re.compile(r'(__repeat_(\d+)_(\d+))_base')
PRIVATE = '@ ( private = "file" ) ;'.split()
DIAGNOSTIC = re.compile(r'"__thor_[a-f0-9]{12}_expression_error_(\d+)_(\d+)_end"')


class Helper:
    def __init__(self, tokens, start, scope):
        self.tokens = tokens
        self.i = start
        self.prefix = PRIVATE if scope else []

    def take(self, expected):
        if isinstance(expected, str):
            expected = expected.split()
        match(
            self.tokens[self.i : self.i + len(expected)] == expected,
            f'changed repetition lowering at token {self.i}, expected {expected[:4]}',
        )
        self.i += len(expected)

    def peek(self, n=0):
        return self.tokens[self.i + n] if self.i + n < len(self.tokens) else None

    def bind(self, name, body):
        self.take(self.prefix)
        self.take(f'{name} :: {body} ;')

    def operand(self, label):
        self.take(self.prefix)
        self.take(f'{label} :: (')
        start = self.i
        depth = 1
        while depth:
            x = self.peek()
            match(x is not None and x not in (';', '{', '}'), 'invalid repetition operand')
            depth += (x == '(') - (x == ')')
            self.i += 1
        match(self.i > start + 1, 'missing repetition operand')
        return self.tokens[start : self.i - 1]

    def check(self, condition):
        self.take(f'# assert ( {condition} ,')
        marker = DIAGNOSTIC.fullmatch(self.peek() or '')
        match(marker is not None, 'repetition diagnostic marker')
        self.i += 1
        self.take(f') ; when {condition} {{')
        return tuple(map(int, marker.groups()))

    def read(self, m):
        key, start, end = m.groups()
        base, count, wide = (key + '_' + x for x in ('base', 'count', 'wide'))
        text = self.operand(base)
        self.take('+ "" ;')
        n = self.operand(count)
        self.take(';')
        a, x = self.check(f'__meta . type_is_integer ( type_of ( __default_value ( {count} ) ) )')
        b, y = self.check(f'{count} >= 0')
        self.bind(wide, f'u128 ( {count} )')
        c, z = self.check(
            f'len ( {base} ) == 0 || {wide} <= u128 ( 16777216 ) / u128 ( max ( len ( {base} ) , 1 ) )'
        )
        match(
            a == c == int(start) and a <= b < int(end) and y == x + 1 and z == y + 1,
            'repetition diagnostic locations',
        )
        ty = f'type_of ( __default_value ( {base} ) )'
        zero = f'( ( {base} ) [ : 0 ] when {ty} == string else {ty} ( "" ) )'
        previous = zero
        limit = len(self.prefix)
        for i in range(128):
            chunk = key + '_chunk_' + str(i)
            result = key + '_result_' + str(i)
            self.bind(
                chunk, base if not i else f'( {last} + {last} ) when ( {wide} >> {i} ) != 0 else {zero}'
            )
            self.bind(
                result,
                f'( {previous} + {chunk} ) when ( {wide} & ( u128 ( 1 ) << {i} ) ) != 0 else {previous}',
            )
            previous, last = result, chunk
            if self.peek(limit) == key:
                break
        self.bind(key, previous)
        for _ in range(3):
            self.take('} else {')
            self.bind(key, zero)
            self.take('} ;')
        return [
            '<constant-repeat>' if self.prefix else '<local-repeat>',
            key,
            str(i + 1),
            str(b),
            '<base>',
            *text,
            '<count>',
            *n,
            '<end>',
            ';',
        ]


def compress(words):
    tokens = [t.text for t in words]
    result = []
    i = 0
    seen = set()
    while i < len(words):
        global_scope = tokens[i] == '@' and tokens[i : i + len(PRIVATE)] == PRIVATE
        field = i + len(PRIVATE) if global_scope else i
        m = BASE.fullmatch(tokens[field]) if field + 1 < len(words) and tokens[field + 1] == '::' else None
        if not m:
            result.append(words[i])
            i += 1
            continue
        match(m[1] not in seen, 'duplicate repetition declaration')
        seen.add(m[1])
        reader = Helper(tokens, i, global_scope)
        compact = reader.read(m)
        result.extend(Word(token, words[i].start, words[reader.i - 1].end) for token in compact)
        i = reader.i
    return result
