"""Independent, sequential accounting of whole Thor and Odin units.

Only this lexer, private name normalization and the fixed library digest are
trusted at the input boundary. The AST, suggested plan and printed ledger
cannot supply or delete a token in the two kernel checks.
"""

from dataclasses import dataclass
import hashlib
import platform
import re

if __package__:
    from .translation_lex import scan_source, significant
    from .translation_sites import END, PREFIX, TOKEN, Mismatch, Outside, match, require
    from .pass_sites import PURE_LIBRARY, VALIDATE, checked_validator_digest
else:
    from translation_lex import scan_source, significant
    from translation_sites import END, PREFIX, TOKEN, Mismatch, Outside, match, require
    from pass_sites import PURE_LIBRARY, VALIDATE, checked_validator_digest


@dataclass(frozen=True)
class Word:
    text: str
    start: int
    end: int


# Reviewed generated probes for imported SDK records. The ordinary and
# generic validators have no external private fields. Select by the native
# target and the fresh emission, never by a digest supplied by a candidate.
SDK_VALIDATORS = {
    'Darwin': (
        'cc7272badf4a9ea2eb7760fa356a1ea3f548ba0af3090de80ea7d65944d6babf',
        (',__reserved:',),
    ),
    'Linux': (
        '9f4288628baab5fc88a4c84087d19a335460f423fdefae129d7be1a646d26aa9',
        tuple(',using ' + field + ':' for field in (
            '__ioprio', '__offset', '__iovecs', '__len', '__contents', '__buffer', '__',
        )),
    ),
}


# Exact normalized helper. The scalar multiplication check never enters
# its record or array branches. The padding probe must compare against
# __builtin.rawptr even when this branch is dormant. Pin that qualification
# along with both multiplication sites and the recursive field calls.
MUL_CORE = 'f215cc0c07cc0b640b240e4513844d4d880c981cca1d982695077a2c64dc9c0c'
MUL_SUPPORT = 'd538f7100a2755fe5de6afae3e3e164cf5674ae1cf2d8c1407517886174d3468'

# Importing core:fmt also emits validation arms for its record fields.
# Keep the smaller, core-only library distinct in the replay ledger.
GENERIC_CORE = 'd4c7bf158df4fee6c74a63604d6a3361b398695ba98d846d5f1dd526e5c16b4a'
GENERIC_LIBRARY = 'edfd9922eb5dad3d408dbf05a3a87a99a079d6f5d84d1793d910628749eb56e1'


# Ordinary checker plus the explicit Integer/Rational branch. It excludes
# padded value expansion and owned results in contextless procedures.
NUMBER_LIBRARY = '9772c2631425df8cf223b6ce7c18e68c3f02a39c688928f10d9cbe52031927dc'


def sdk_probes(raw):
    # Inspect identifiers in the fresh build only. Comments and strings may
    # contain generated examples, including the spelling of a padding probe.
    suffix = VALIDATE[2:] + '_modepadding_type_13'
    if suffix not in raw:
        return False
    return any(t.kind == 'word' and t.text.endswith(suffix) and PREFIX.fullmatch(t.text[:-len(suffix)])
               for t in scan_source(raw.encode('utf8'), thor=False))


def library_end(raw, start, prefix, expanded=False, *, generic=False, numbers=False):
    label = 'pure_validate' if generic else VALIDATE[2:]
    last = raw.find('\n' + prefix + label + '::proc ', start)
    end = raw.find('\n', last + 1)
    match(start < last < end, 'incomplete type validator')
    body = raw[start:end]
    # Keep the digest over the full text. Normalizing only the generated
    # prefix could otherwise confuse an SDK field with a private identifier.
    plain = body.replace(prefix, '')
    expected = GENERIC_LIBRARY if generic else PURE_LIBRARY
    if numbers:
        require(not generic and not expanded, 'unreviewed combined number validator')
        expected = NUMBER_LIBRARY
    if expanded:
        system = platform.system()
        require(system in SDK_VALIDATORS, f'unreviewed SDK type validator for {system}')
        expected, fields = SDK_VALIDATORS[system]
        for field in fields:
            match(plain.count(field) == 1, 'expected external reserved field')
            plain = plain.replace(field, ',')
    match('__' not in plain, 'foreign private name inside type validator')
    digest = checked_validator_digest(body.replace(prefix, '__'), generic=generic)
    if generic:
        match(digest in (GENERIC_CORE, GENERIC_LIBRARY), 'unreviewed type validator')
        return end, '<generic-core-library>' if digest == GENERIC_CORE else '<generic-library>'
    match(digest == expected, 'unreviewed type validator')
    return end


def project_words(raw, target, less, expanded):
    """Project the lossless stream onto the existing project grammar."""
    data = raw.encode('utf8')
    try:
        tokens = scan_source(data, thor=not target)
    except Outside as exc:
        if target:
            raise Mismatch(f'invalid target syntax: {exc}') from exc
        raise
    for token in tokens:
        if token.kind == 'comment' and re.match(r'//[ \t]*\+(?:build|ignore|private|lazy|no-instrumentation)\b', token.text):
            reason = f'file selection comment at byte {token.start}'
            if target:
                raise Mismatch(reason)
            raise Outside(reason)
    # Only identifier tokens determine namespace identity. A string or
    # comment spelling an unrelated private name is not a declaration.
    prefixes = {m[0] for t in tokens if t.kind == 'word' and t.text != less
                and (m := PREFIX.match(t.text))} if target else set()
    match(len(prefixes) <= 1, 'expected one generated namespace')
    prefix = next(iter(prefixes), '')
    first = ('@(private="file")\n' + prefix + VALIDATE[2:] + '_mode::').encode()
    result = []
    multiplication = MUL_SUPPORT
    generic = ('@(private="file")\n' + prefix + 'pure_validate_mode::').encode()
    skip = 0
    interpolation = 0
    begin = 0
    for t in significant(tokens, thor=not target):
        word, start, end = t.text, t.start, t.end
        if start < skip:
            continue
        if target and prefix and word == prefix+'struct_generic_mul' and data.startswith((word+'::').encode(),start):
            end=data.find(b'\n}\n',start)
            require(end>start,'unrecognized multiplication support')
            body=data[start:end+2].decode()
            require('__' not in body.replace(prefix,''),'unreviewed private identifiers in multiplication')
            digest=hashlib.sha256(body.replace(prefix,'__').encode()).hexdigest()
            require(digest == multiplication, 'unreviewed multiplication support')
            skip=end+2
            result.append(Word('<struct-mul-library>',start,skip))
            continue
        if target and prefix and word == '@' and data.startswith(generic, start):
            body = data[start:].decode()
            size, token = library_end(body, 0, prefix, generic=True)
            # The multiplication and validator helpers must have exactly
            # the same set of SDK field probes. Reject mixing variants.
            multiplication = MUL_CORE if token == '<generic-core-library>' else MUL_SUPPORT
            skip = start + len(body[:size].encode())
            result.append(Word(token, start, skip))
            continue
        if target and prefix and word == '@' and data.startswith(first, start):
            # Pin the exact body. library_end uses character offsets.
            body = data[start:].decode()
            marker = 'when T==' + prefix + 'big.Integer || T==' + prefix + 'big.Rational'
            numbers = marker in body.partition('\n' + prefix + VALIDATE[2:] + '::proc ')[0]
            size = library_end(body, 0, prefix, expanded, numbers=numbers)
            skip = start + len(body[:size].encode())
            # Keep the variants distinct in the kernel-checked token list.
            result.append(Word('<number-library>' if numbers else '<pure-library>', start, skip))
            continue
        if t.kind == 'tag' and word.strip() == '#+feature using-stmt':
            result.append(Word('<using-stmt>',start,end))
            continue
        if t.kind == 'tag':
            require(not target and word.strip() == '#+vet no_alloc',
                    f'source byte {start}, expected a supported file directive')
            result.extend(Word(w, start + a, start + b) for w,a,b in
                          [('#',0,1),('+',1,2),('vet',2,5),('no_alloc',6,14)])
            result.append(Word(';', end, end))
            continue
        if t.kind == 'interpolation-start':
            if not interpolation:
                begin = start
            interpolation += 1
        if interpolation:
            if t.kind == 'interpolation-end':
                interpolation -= 1
                if not interpolation:
                    require(data[begin:begin+2] == b'f"', f'source byte {begin}, unsupported interpolation')
                    result.append(Word('f', begin, begin+1))
                    result.append(Word(data[begin+1:end].decode(), begin+1, end))
            continue
        if target and word == less:
            word = '<basic-less>'
        elif target and word.startswith('__'):
            match(prefix and word.startswith(prefix), f'unrecognized private identifier at byte {start}')
            word = '__' + word[len(prefix):]
        if target and word.startswith('" [' + prefix + 'pure_type_site_'):
            word = word.replace(prefix, '__', 1)
        if (target and prefix and [w.text for w in result[-4:]] == ['{', '#', 'panic', '(']
                and re.fullmatch('"' + re.escape(prefix) + r'fn_safety_instance_[0-9]+_end"', word)):
            word = word.replace(prefix, '__', 1)
        result.append(Word(word, start, end))
    return result


def scan(raw, *, target=False, allow_plain=False, less=None, expanded=False):
    """Record byte positions and insert statement boundaries, including at EOF."""
    if allow_plain:
        return project_words(raw, target, less, expanded)
    require(
        raw.isascii() and not re.search(r'[^\x20-\x7e\t\n\r]|\r(?!\n)', raw), 'expected ASCII with LF or CRLF'
    )
    prefixes = set(PREFIX.findall(raw)) if target else set()
    if less:
        prefixes.discard(PREFIX.match(less)[0])
    if target:
        match(len(prefixes) == 1, 'expected one generated namespace')
    prefix = next(iter(prefixes), '')
    start_library = '@(private="file")\n' + prefix + VALIDATE[2:] + '_mode::'
    result = []
    i = 0
    while i < len(raw):
        start = i
        if target and prefix and raw.startswith(start_library, start):
            i = library_end(raw, start, prefix, expanded)
            result.append(Word('<pure-library>', start, i))
            continue
        token = TOKEN.match(raw, i)
        if not token or raw.startswith('/*', i):
            raise (Mismatch if target else Outside)(f'unsupported token at byte {i}')
        word, i = token[0], token.end()
        if word == '\n':
            if (
                result
                and result[-1].text != 'import'
                and (END.fullmatch(result[-1].text[-1]) or result[-1].text == '<pure-library>')
            ):
                result.append(Word(';', start, i))
            continue
        if word.isspace():
            continue
        if word.startswith('//'):
            require(not word.lstrip('/').lstrip().startswith(('+', '#')), 'unmodeled file directive')
            continue
        if target and word == less:
            word = '<basic-less>'
        elif target and word.startswith('__'):
            match(prefix and word.startswith(prefix), f'unrecognized private identifier at byte {start}')
            word = '__' + word[len(prefix) :]
        if target and word.startswith('" ['):
            match(
                word.startswith('" [' + prefix + 'pure_type_site_'),
                f'unrecognized type-site label at byte {start}',
            )
            word = word.replace(prefix, '__', 1)
        result.append(Word(word, start, i))
    if result and END.fullmatch(result[-1].text[-1]):
        result.append(Word(';', i, i))
    return result


def ledger(output, side, words):
    """Attach the kernel grammar's disjoint operation groups to raw token spans."""
    index, parts = 0, []
    for line in output.splitlines():
        if not line.startswith('ACCOUNT ' + side + ' '):
            continue
        _, _, kind, role, payload = line.split(' ', 4)
        expected = payload.split('\t')
        start = index
        for wanted in expected:
            if index == len(words):
                raise Mismatch(f'{side} ended early at {role}, expected {wanted!r}')
            word = words[index]
            match(
                word.text == wanted,
                f'{side} byte {word.start} in {role}, expected {wanted!r}, found {word.text!r}',
            )
            index += 1
        parts.append(
            dict(kind=kind, role=role, tokens=[start, index], span=[words[start].start, words[index - 1].end])
        )
    if not parts:
        raise RuntimeError('missing Lean accounting for ' + side)
    if index != len(words):
        raise Mismatch(f'unaccounted {side} token at byte {words[index].start}')
    return parts
