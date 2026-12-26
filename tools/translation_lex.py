"""Lossless Thor/Odin lexemes with half-open UTF-8 byte spans.

Keep trivia, file tags and interpolation delimiters. A separate traversal
projects statement boundaries. Neither the frontend AST nor generated Odin
can tell this reader to skip a region of the source.
"""

from dataclasses import dataclass
import re

if __package__:
    from .translation_sites import Outside
else:
    from translation_sites import Outside


@dataclass(frozen=True, slots=True)
class Lexeme:
    kind: str
    text: str
    start: int
    end: int

    @property
    def trivia(self):
        return self.kind in ('blank', 'newline', 'comment', 'bom', 'continuation')


# The integer prefixes and imaginary suffixes agree with frontend/tokenizer.
# Requiring a digit after an exponent keeps a malformed literal out.
NUM = re.compile(
    r'0(?:b[01_]+|o[0-7_]+|d[0-9_]+|z[0-9a-bA-B_]+|[xh][a-fA-F0-9_]+)'
    r'|(?:[0-9][0-9_]*(?:\.(?!\.)[0-9_]*)?|\.[0-9][0-9_]*)(?:[Ee][+-]?[0-9][0-9_]*)?[ijk]?'
)
OP = re.compile(
    r'\.\.[<=]?|---|::|:=|:>|->|\+\+|--|==|!=|<=|>=|'
    r'&&=?|\|\|=?|<<=?|>>=?|&~=?|%%=?|\*\*=?|[-+*/%&|~]=|[-+=*/%&^|~!<>(){}\[\].,?:;$@#]'
)
SPACE = re.compile(r'[ \t\r]+')
TAG = re.compile(r'[^\n]*?(?=//|/\*|\n|\Z)')
CONTINUE = re.compile(r'\\[ \t\r]*\n')
NONTERMINAL = frozenset(
    """
    import foreign package when where if else for switch in not_in do case
    defer proc struct union enum bit_set bit_field map dynamic auto_cast cast
    transmute distinct using or_else asm matrix
""".split()
)
PAIRS = {'(': ')', '[': ']', '{': '}'}


def line_column(raw, offset):
    """Thor offsets count UTF-8 bytes. Display and caller columns count Unicode scalars."""
    prefix = raw[:offset]
    return prefix.count(b'\n') + 1, len(prefix.rsplit(b'\n', 1)[-1].decode('utf8')) + 1


class Scanner:
    def __init__(self, source, *, thor=True):
        self.text = source
        self.pos = 0
        self.offset = 0
        self.thor = thor

    def fail(self, reason):
        raise Outside(f'source byte {self.offset}, {reason}')

    def piece(self, kind, end):
        text = self.text[self.pos : end]
        start = self.offset
        self.pos = end
        self.offset += len(text.encode('utf8'))
        return Lexeme(kind, text, start, self.offset)

    def quoted(self, quote):
        s = self.text
        delim = quote * 3 if quote != "'" and s.startswith(quote * 3, self.pos) else quote
        i = self.pos + len(delim)
        while i < len(s):
            if s.startswith(delim, i):
                return self.piece('rune' if quote == "'" else 'string', i + len(delim))
            if quote != '`':
                if s[i] == '\n' and len(delim) == 1:
                    break
                if s[i] == '\\':
                    i += 1
            i += 1
        self.fail('unterminated quoted literal')

    def field(self, allow_format):
        stack = []
        while self.pos < len(self.text):
            s = self.text
            ch = s[self.pos]
            if not stack and ch == '}':
                yield self.piece('field-end', self.pos + 1)
                return
            if not stack and allow_format and ch == ':':
                yield self.piece('format-start', self.pos + 1)
                if s.startswith("'", self.pos):
                    yield self.quoted("'")
                while self.pos < len(s):
                    if s[self.pos] == '}':
                        yield self.piece('field-end', self.pos + 1)
                        return
                    if s[self.pos] == '{':
                        yield self.piece('width-start', self.pos + 1)
                        yield from self.field(False)
                    else:
                        i = self.pos + 1
                        while i < len(s) and s[i] not in '{}':
                            i += 1
                        yield self.piece('format', i)
                break
            if ch in PAIRS:
                stack.append(PAIRS[ch])
            elif ch in ')]}':
                if not stack or stack.pop() != ch:
                    self.fail('unbalanced interpolation')
            yield from self.one()
        self.fail('unterminated interpolation field')

    def interpolation(self):
        s = self.text
        delim = self.pos + (2 if s.startswith('f!', self.pos) else 1)
        quote = s[delim]
        yield self.piece('interpolation-start', delim + 1)
        i = self.pos
        while i < len(s):
            ch = s[i]
            if ch == '\\' and quote == '"':
                i += 2
                continue
            if ch == '\n' and quote == '"':
                break
            if ch in '{}' and s.startswith(ch * 2, i):
                i += 2
                continue
            if ch not in '{}' and ch != quote:
                i += 1
                continue
            if i > self.pos:
                yield self.piece('literal-part', i)
            if ch == quote:
                yield self.piece('interpolation-end', i + 1)
                return
            if ch == '}':
                self.fail('unmatched interpolation brace')
            yield self.piece('field-start', i + 1)
            yield from self.field(True)
            i = self.pos
        self.fail('unterminated interpolation literal')

    def one(self):
        s, i = self.text, self.pos
        ch = s[i]
        if ch == '\ufeff' and not i:
            yield self.piece('bom', 1)
        elif ch == '\n':
            yield self.piece('newline', i + 1)
        elif ch in ' \t\r':
            yield self.piece('blank', SPACE.match(s, i).end())
        elif s.startswith(('//', '#!'), i):
            j = s.find('\n', i)
            # Like the frontend, end a line comment before both CRLF
            # bytes. The following blank and newline still cover them.
            if j > i and s[j - 1] == '\r':
                j -= 1
            yield self.piece('comment', j if j >= 0 else len(s))
        elif s.startswith('/*', i):
            depth, j = 1, i + 2
            while depth and j < len(s):
                if s.startswith('/*', j):
                    depth, j = depth + 1, j + 2
                elif s.startswith('*/', j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if depth:
                self.fail('unterminated block comment')
            yield self.piece('comment', j)
        elif s.startswith('#+', i):
            yield self.piece('tag', TAG.match(s, i).end())
        elif self.thor and s.startswith(('f"', 'f!"', 'f`', 'f!`'), i):
            yield from self.interpolation()
        elif ch in ('"', "'", '`'):
            yield self.quoted(ch)
        elif ch.isalpha() or ch == '_':
            j = i + 1
            while j < len(s) and (s[j].isalpha() or s[j].isdecimal() or s[j] == '_'):
                j += 1
            yield self.piece('word', j)
        elif num := NUM.match(s, i):
            yield self.piece('number', num.end())
        elif op := OP.match(s, i):
            end = op.end()
            if not self.thor and op[0] == '**=':
                end -= 1
            yield self.piece('operator', end)
        elif cont := CONTINUE.match(s, i):
            yield self.piece('continuation', cont.end())
        else:
            self.fail(f'unrecognized character {ch!r}')

    def read(self):
        if '\0' in self.text:
            self.offset = len(self.text.partition('\0')[0].encode('utf8'))
            self.fail('NUL in source')
        while self.pos < len(self.text):
            yield from self.one()


def scan_source(data, *, thor=True):
    try:
        text = data.decode('utf8')
    except UnicodeDecodeError as exc:
        raise Outside(f'source byte {exc.start}, invalid UTF-8') from exc
    return list(Scanner(text, thor=thor).read())


def significant(tokens, *, thor=True):
    """Apply the tokenizer's newline rule, including across comments."""
    pending = False
    end = 0
    for t in tokens:
        end = t.end
        if t.kind == 'continuation':
            pending = False
        if t.kind == 'newline' and pending:
            yield Lexeme('inserted', ';', t.start, t.start)
            pending = False
        if t.trivia:
            continue
        yield t
        pending = (
            t.kind in ('number', 'string', 'rune', 'interpolation-end')
            or t.kind == 'word'
            and t.text not in NONTERMINAL
            or t.kind == 'operator'
            and (t.text in ('?', '^', ')', ']', '}', '---', '--') or (not thor and t.text == '++'))
        )
    if pending:
        yield Lexeme('inserted', ';', end, end)
