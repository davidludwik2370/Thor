"""Bind the additional resolution check to the actual pair being certified.

An inherited body can be re-read directly as Odin. A transformed body needs
its own site correspondence before its references can be compared. An
unresolved correspondence keeps the whole project outside the checked
fragment, even if the linked token and effect checks passed.
"""

import hashlib
import json
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import tempfile

if __package__:
    from .translation_access import Permissions
    from .translation_structure import Tree, Target
    from .translation_names import Workspace, paired, Use, Binding, native_context
    from .translation_identity import Shape, shape, Types, primitive, fields
    from .translation_dispatch import Calls, Argument, Signature, Parameter, closed
    from .translation_flow import EXPOSED, Reader
    from .translation_interfaces import ENUM_MEMBERS
    from .translation_sites import Outside, match, require
else:
    from translation_access import Permissions
    from translation_structure import Tree, Target
    from translation_names import Workspace, paired, Use, Binding, native_context
    from translation_identity import Shape, shape, Types, primitive, fields
    from translation_dispatch import Calls, Argument, Signature, Parameter, closed
    from translation_flow import EXPOSED, Reader
    from translation_interfaces import ENUM_MEMBERS
    from translation_sites import Outside, match, require


def comparator_id(proc, formal):
    signature = json.dumps([[proc], [formal], None], ensure_ascii=False, separators=(',', ':'))
    return '__default_' + hashlib.sha256(signature.encode()).hexdigest()[:16]


def inherited(plan):
    """Only an additional private metadata import may change the context."""
    src = [t.text for t in plan.source]
    dst = [t.text for t in plan.target]
    if src == dst:
        return True
    for i, t in enumerate(dst):
        if t == 'import' and dst[i : i + 4] == ['import', '__meta', '"base:intrinsics"', ';']:
            return dst[:i] + dst[i + 4 :] == src
    return False


# Only after ThorLink.project has checked the complete ledgers. Parse a
# projection of the actual target. Do not use source text to fill a hole.
PRIVATE = frozenset(
    """
check-type type-library using-feature meta builtin pure scratch initialize cleanup allocator
choice-validator caller-allocator promote-result promotion-frame return-owner temporaries temporary-allocator instance-guard aggregate-library generic-library numeric default-value optional validate-import sequence format builder scoped source big-runtime
""".split()
)


def phase_call(xs):
    """Read the call from its checked type witness, never from the source.

    ThorLink has already checked the substituted value. The reference here
    is a type witness and does not execute a second runtime call.
    """
    if '__meta' not in xs:
        return xs, None
    prefix = ['__meta', '.', 'type_proc_return_type', '(', 'type_of', '(', '__meta', '.', 'procedure_of', '(']
    suffix = [')', ')', ',', '0', ')', '(']
    reason = 'non-scalar phase witness'
    # A required argument can itself be folded. Remove a witness only at
    # its own matched depth. Never treat the innermost number as the result.
    calls, stack = [], []
    depth = 0
    folded = None
    i = 2
    while i < len(xs) - 1:
        if xs[i] == '__meta':
            qualified = xs[i+11:i+12] == ['.'] and xs[i+13:i+14] == ['(']
            require(xs[i : i + 10] == prefix and (xs[i + 11 : i + 12] == ['('] or qualified), reason)
            stack.append(depth)
            i += len(prefix)
        elif xs[i] == ')' and stack and stack[-1] == depth:
            require(
                xs[i : i + 6] == suffix
                and xs[i + 7 : i + 8] == [')']
                and xs[i + 6].isascii()
                and xs[i + 6].isdecimal()
                and calls[-1:] == [')'],
                reason,
            )
            stack.pop()
            if depth == 0:
                require(i + 8 == len(xs) - 1, reason)
                folded = int(xs[i + 6])
            i += 8
        else:
            depth += (xs[i] == '(') - (xs[i] == ')')
            require(depth >= 0, reason)
            calls.append(xs[i])
            i += 1
    require(not stack and depth == 0 and xs[-1] == ';', reason)
    return xs[:2] + calls + [';'], folded


def fixed_operands(xs, helpers):
    # Reconstruct the actual operand uses, including address captures.
    # The kernel independently checks each helper body and length witness.
    result = []
    i = 0
    while i < len(xs):
        if xs[i] not in helpers or helpers[xs[i]][0] != 'cell-helper':
            result.append(xs[i])
            i += 1
            continue
        reason = 'invalid fixed element helper'
        _, helper = helpers.pop(xs[i])
        address = xs[i].startswith('__address_')
        require(xs[i+1] == '(', reason)
        level = 1
        j = i+2
        while j < len(xs) and level:
            level += (xs[j] == '(') - (xs[j] == ')')
            j += 1
        parts = components(xs[i+2:j-1])
        require(not level and len(parts) == 3, reason)
        operands = []
        for n, part in enumerate(parts[:2]):
            k = helper.index('__capture_' + str(n), helper.index('{'))
            if helper[k+1] == '^':
                require(len(part) == 4 and part[:2] == ['&','('] and part[-1] == ')', reason)
                part = part[2:3]
            require(len(part) == 1, reason)
            operands.append(part[0])
        base, bound = operands
        witness = parts[2]
        if address:
            require(result and result[-1] == '(' and xs[j:j+2] == [')','^'] and witness[0] == '^', reason)
            result.pop()
            j += 2
            witness = witness[1:]
        if witness[:2] == ['__builtin','.']:
            witness = witness[2:]
        require(witness == ['type_of','(','__sequence','.','element','(',base,')',')'],reason)
        result.extend([base,'[',bound,']'])
        i = j
    return result


def components(xs):
    """Split the argument list at its own delimiter depth."""
    current, stack, result = [], [], []
    pairs = {'(': ')', '[': ']', '{': '}'}
    for x in xs:
        if x == ',' and not stack:
            require(current, 'empty argument')
            result.append(current)
            current = []
            continue
        if x in pairs:
            stack.append(pairs[x])
        elif x in pairs.values():
            require(stack and stack[-1] == x, 'unbalanced argument')
            stack.pop()
        current.append(x)
    require(not stack, 'unclosed argument')
    return result + ([current] if current else [])


def optional_result(xs, helpers):
    """Recover only present fallback expressions, never the dummy status."""
    reason = 'optional result witness'
    require(xs.count('or_else') == 1, reason)
    j = xs.index('or_else')
    start = 1 if xs[0] == 'return' else next((k + 1 for k, x in enumerate(xs[:j]) if x in ('=', ':=')), 0)
    if xs[j+1:j+3] == ['__builtin', '.']:
        require(xs[j+3:j+7] == ['expand_values', '(', '__builtin', '.'], reason)
        xs = xs[:j+1] + xs[j+3:j+5] + xs[j+7:]
    require(start and xs[j + 1 : j + 5] == ['expand_values', '(', 'type_of', '('] and len(xs) > j + 6, reason)
    helper = helpers.pop(xs[j + 5], None)
    require(helper and helper[0] == 'optional-helper', reason)
    body = helper[1]
    require('struct' in body, reason)
    n = body.count('$') - 1
    labels = [x for x in body[body.index('struct') :] if re.fullmatch('v[0-9]+', x)]
    require(n > 1 and labels == [f'v{k}' for k in range(n)], reason)
    witness = ['('] + xs[start:j] + [')', ')', '{']
    require(xs[j + 6 : j + 6 + len(witness)] == witness and xs[-4:] == [';', '}', ')', ';'], reason)
    entries = components(xs[j + 6 + len(witness) : -4])
    names = xs[: start - 1 : 2] if start > 1 else [None] * n
    require(len(names) == n, reason)
    items = []
    for name, label in zip(names, labels):
        if items:
            items.append(',')
        if name == '_':
            items.append('_')
        else:
            require(entries and entries[0][:2] == [label, '='] and len(entries[0]) > 2, reason)
            items.extend(entries.pop(0)[2:])
    require(not entries, reason)
    return xs[: j + 1] + ['('] + items + [')', ';']


def stored_index(value, captures, constants=(), nested=None):
    """Read the actual bound store. Remove only a generated capture's
    parentheses. Leave source grouping and operator order for the target AST.
    """
    reason = 'inconsistent indexed operand'
    out = []
    pos = 0

    def peek():
        return value[pos] if pos < len(value) else None

    def take():
        nonlocal pos
        require(pos < len(value), reason)
        out.append(value[pos])
        pos += 1

    def atom():
        nonlocal pos
        while peek() in ('+', '-'):
            take()
        x = peek()
        require(x is not None, reason)
        if x == '(':
            slot = re.fullmatch(r'__capture_(0|[1-9][0-9]*)', value[pos+1]) if pos+1 < len(value) else None
            if slot:
                require(len(slot[1]) <= len(str(len(captures))) and int(slot[1]) < len(captures), reason)
                var, ref = captures[int(slot[1])]
                suffix = ['^', ')'] if ref else [')']
                require(value[pos+2:pos+2+len(suffix)] == suffix, reason)
                out.append(var)
                pos += 2 + len(suffix)
                while peek() == '.':
                    take()
                    require(peek() and peek().isidentifier(), reason)
                    take()
            else:
                take()
                expression()
                require(peek() == ')', reason)
                take()
            # A closed subscript is emitted directly against the capture.
            # Preserve the additional grouping on a folded negative index.
            if peek() == '[':
                take()
                expression()
                require(peek() == ']', reason)
                take()
        elif nested is not None and x.startswith('__access_'):
            inner, consumed = nested(value[pos:], 0, captures)
            out.extend(inner)
            pos += consumed
        elif re.fullmatch(r'0|[1-9][0-9]{0,18}', x):
            take()
        else:
            require(x.isidentifier() and not x.startswith('__'), reason)
            take()
            if peek() == '(':
                take()
                if peek() != ')':
                    expression()
                require(peek() == ')', reason)
                take()
            else:
                require(x in constants, reason)

    def product():
        atom()
        while peek() == '*':
            take()
            atom()

    def expression():
        product()
        while peek() in ('+', '-'):
            take()
            product()

    expression()
    require(pos == len(value), reason)
    return out


def path_operands(xs, helpers, constants=()):
    """Follow actual captures and type-query chains in the emitted expression.

    Lean checks each generated body and its precise placement separately.
    Consume every helper once, without counting type queries as source reads.
    """
    reason = 'inconsistent indexed operand'

    def take(label):
        require(label in helpers and helpers[label][0] == 'path-helper', reason)
        return helpers.pop(label)[1]

    def capture(arg):
        if len(arg) == 4 and arg[:2] == ['&', '('] and arg[-1] == ')':
            require(arg[2].isidentifier(), reason)
            return arg[2], True
        require(len(arg) == 1 and arg[0].isidentifier(), reason)
        return arg[0], False

    def forwarded(arg, parent):
        grouped = len(arg) == 3 and arg[0] == '(' and arg[2] == ')'
        require(grouped or len(arg) == 1, reason)
        slot = re.fullmatch(r'__capture_(0|[1-9][0-9]*)', arg[1] if grouped else arg[0])
        require(slot and len(slot[1]) <= len(str(len(parent))) and int(slot[1]) < len(parent), reason)
        name, ref = parent[int(slot[1])]
        require(ref != grouped, reason)
        return name, ref

    def expand(words, depth, parent=None):
        address = words[:1] == ['(']
        if address:
            words = words[1:]
        prefix = '__address_' if address else '__access_'
        require(words, reason)
        key = words[0]
        require(key.startswith(prefix) and key.endswith('_query') == (depth > 0), reason)
        body = take(key)
        require(words[1:2] == ['('], reason)
        end = 2
        nest = 1
        while end < len(words) and nest:
            nest += (words[end] == '(') - (words[end] == ')')
            end += 1
        require(not nest, reason)
        args = components(words[2:end-1])
        require(len(args) >= 2, reason)
        captures = [capture(arg) if parent is None else forwarded(arg, parent) for arg in args[:-1]]
        witness = args[-1]
        if address:
            require(captures[0][1] and witness[:1] == ['^'] and words[end:end+2] == [')', '^'], reason)
            witness = witness[1:]
            end += 3  # opening parenthesis, closing parenthesis, dereference
        if witness[:2] == ['__builtin', '.']:
            witness = witness[2:]
        section = witness[:4] == ['type_of', '(', '__default_value', '(']
        if depth:
            # The witness is unevaluated. Follow the row helper selected by
            # the root capture mode, never whichever helper happens to exist.
            stem = key.removesuffix('_query')
            body = take(stem)
            if not address and not section and captures[0][1]:
                pointer = stem.replace('__access_', '__address_', 1)
                body = take(pointer)
                if depth > 1:
                    take(pointer+'_query')
        names = [var for var, _ in captures]
        require(len(set(names)) == len(names), reason)
        if section:
            require(not address and parent is None and
                    witness[4:] == ['(', names[0], ')', '[', ':', '0', ']', ')', ')'], reason)
            # In a high-only slice the one saved operand is bound_1.
            # Never infer its side from the number of stores.
            endpoints = [[], []]
            prior = -1
            for pos, token in enumerate(body):
                if not token.startswith('__access_') or '_bound_' not in token or body[pos+1:pos+2] != [':=']:
                    continue
                slot = token.rsplit('_', 1)[-1]
                require(slot in ('0', '1') and int(slot) > prior and ';' in body[pos+2:], reason)
                prior = int(slot)
                endpoints[prior] = stored_index(body[pos+2:body.index(';', pos+2)], captures, constants, expand)
            require(prior >= 0, reason)
            return [names[0], '[', *endpoints[0], ':', *endpoints[1], ']'], end
        require(witness[:6] == ['type_of', '(', '__sequence', '.', 'element', '(']
                and witness[-2:] == [')', ')'] and len(witness) > 8, reason)
        base = witness[6:-2]
        if parent is not None:
            require(stored_index(base, parent) == [names[0]], reason)
            base = [names[0]]
        elif base[0].startswith('__access_') or (len(base) > 1 and base[0] == '(' and base[1].startswith('__address_')):
            first, consumed = expand(base, depth+1)
            base = first + base[consumed:]
        else:
            require(base[0] == names[0] or base[:2] == ['(', names[0]], reason)
        stores = [i for i, x in enumerate(body) if x.endswith('_bound_0') and body[i+1:i+2] == [':=']]
        require(len(stores) == 1, reason)
        i = stores[0]+2
        require(';' in body[i:], reason)
        value = body[i:body.index(';', i)]
        if value[:3] == ['(', '__struct_generic_sub', '(']:
            # The integer extent selects the scalar branch. Read its actual
            # operands and demand the same operands on the generic path.
            # The Lean ledger independently checks the full guard and site.
            require(len(value) > 8 and value[3].isidentifier() and value[4] == ','
                    and 'else' in value and value[-1] == ')', reason)
            direct = value[len(value)-value[::-1].index('else'):-1]
            require(direct[:2] == [value[3], '-'] and len(direct) > 2, reason)
            j = 5 + len(direct[2:])
            require(value[5:j] == direct[2:] and value[j:j+1] == [',']
                    and value[j+2:j+4] == [')', 'when'], reason)
            index = direct[:2] + stored_index(direct[2:], captures, constants)
        else:
            index = stored_index(value, captures, constants, expand)
        return base + ['['] + index + [']'], end

    result = []
    j = 0
    while j < len(xs):
        key = xs[j+1] if xs[j] == '(' and j+1 < len(xs) and xs[j+1].startswith('__address_') else xs[j]
        if key in helpers and helpers[key][0] == 'path-helper':
            path, count = expand(xs[j:], 0)
            result.extend(path)
            j += count
        else:
            result.append(xs[j])
            j += 1
    return result


def range_guard(xs, helpers):
    """Only the three stores execute their producers. Ignore type witnesses."""
    reason = 'range helper needs three ordered calls'
    result = []
    j = 0
    while j < len(xs):
        if xs[j] not in helpers or helpers[xs[j]][0] != 'range-helper':
            result.append(xs[j])
            j += 1
            continue
        require(xs[j + 1 : j + 4] == ['(', 'true', ')'], reason)
        body = helpers.pop(xs[j])[1]
        stores = [k for k, x in enumerate(body) if x == '=']
        bounds = [v for v in body if v in ('<', '<=')]
        require(
            len(stores) == 3
            and len(bounds) == 1
            and all(body[k + 2 : k + 5] == ['(', ')', ';'] for k in stores),
            reason,
        )
        value, lo, hi = (body[k + 1] for k in stores)
        result.extend(
            [value, '(', ')', 'in', lo, '(', ')', '..<' if bounds[0] == '<' else '..=', hi, '(', ')']
        )
        j += 4
    return result


def high_view(xs, helpers):
    sites = [i for i, x in enumerate(xs) if x in helpers and helpers[x][0] == 'high-helper']
    reason = 'slice helper capture'
    require(len(sites) == 1, reason)
    j = sites[0]
    body = helpers.pop(xs[j])[1]
    require(
        xs[j + 1 : j + 4] == ['(', '&', '(']
        and xs[j + 5 : j + 9] == [')', ',', '&', '(']
        and len(xs) > j + 10,
        reason,
    )
    base, high = xs[j + 4], xs[j + 9]
    witness = [
        ')',
        ',',
        '__builtin',
        '.',
        'type_of',
        '(',
        '__default_value',
        '(',
        '(',
        base,
        ')',
        '[',
        ':',
        '0',
        ']',
        ')',
        ')',
        ')',
    ]
    require(
        xs[j + 10 : j + 10 + len(witness)] == witness
        and body.count('__capture_0') == 2
        and body.count('__capture_1') == 2
        and 'normalize' in body,
        reason,
    )
    return xs[:j] + [base, '[', ':', high, ']'] + xs[j + 10 + len(witness) :]


def location_call(xs):
    reason = 'library source location'
    require(xs.count('__source_runtime') == 1, reason)
    j = xs.index('__source_runtime')
    require(
        xs[j - 3 : j + 4] == [',', 'loc', '=', '__source_runtime', '.', 'Source_Code_Location', '{']
        and xs[-4:] == [';', '}', ')', ';']
        and len(components(xs[j + 4 : -4])) == 4,
        reason,
    )
    return xs[: j - 3] + [')', ';']


def range_builder(xs, body):
    reason = 'range builder captures'
    require(xs[3] == '(' and body.count('for') == 1 and body.count('=') == 2, reason)
    ref = xs[4:6] == ['&','(']
    bound = None
    if xs[4] != '[':
        bound = xs[6] if ref else xs[4]
        call = ['&','(',bound,')'] if ref else [bound]
        require(xs[4:7+len(call)] == call + [',','[',']'], reason)
        capture = ['(', '__capture_0', '^', ')'] if ref else ['(', '__capture_0', ')']
    else:
        require(xs[4:7] == ['[', ']', 'type_of'], reason)
    i = body.index('for')
    assignments = [k for k, x in enumerate(body[:i]) if x == '=']
    require(
        len(assignments) == 2
        and body[i + 2] == 'in'
        and body[i + 4] in ('..<', '..=')
        and body[i + 6 : i + 11] == ['{', '__comprehension', '.', 'append_one', '('],
        reason,
    )
    endpoints = []
    for k, ref in zip(assignments, (body[i + 3], body[i + 5])):
        a = body.index(';', k)
        prev = max(j for j in range(k) if body[j] == ';')
        require(body[prev + 1] == ref, reason)
        if bound is not None and endpoints:
            require(body[k+1:a] == capture, reason)
            endpoints.append(bound)
        else:
            require(a == k + 2, reason)
            endpoints.append(body[k + 1])
    end = body.index(';', i)
    args = components(body[i + 11 : end] + ['}'])
    require(len(args) == 3 and args[0][0] == '&', reason)
    if bound is not None:
        require(args[1][2:] == capture and body[i+1] == '_', reason)
        args[1] = args[1][:2] + [bound]
    return xs[:2] + ['['] + args[1] + body[i : i + 3] + [endpoints[0], body[i + 4], endpoints[1], ']', ';']


def integer_update(xs, helpers):
    """Recover the ordered places and snapshots from the actual target.
    The kernel separately checks the complete destruction and store tail.
    """
    reason = 'Integer parallel assignment needs ordered snapshots'
    require(xs[0] == '{' and xs[-2:] == ['}', ';'], reason)
    lhs, rhs = [], []
    i = 1
    while xs[i].startswith('__big_target_') and xs[i+1] == ':=':
        require(xs[i+2:i+4] == ['&', '('] and xs[i+5:i+7] == [')', ';'], reason)
        lhs.append([xs[i+4]])
        i += 7
    while xs[i].startswith('__big_rhs_'):
        end = xs.index(';', i)
        expr = xs[xs.index('=', i, end)+1:end]
        if expr[:4] == ['__big', '.', 'compiler_clone', '(']:
            require(len(expr) == 6 and expr[5] == ')', reason)
            rhs.append(expr[4:5])
        else:
            entry = helpers.pop(expr[0], None)
            require(entry and entry[0] == 'integer-operator', reason)
            body = entry[1]
            op = body[body.index('binary') + 6]
            args = components(expr[2:-1])
            require(len(args) == 3 and op in ('"+"', '"-"', '"*"')
                    and all(len(a) == 4 and a[:2] == ['&', '('] and a[3] == ')' for a in args[:2]), reason)
            rhs.append([args[0][2], op[1], args[1][2]])
        i = end + 1
    require(lhs and len(lhs) == len(rhs), reason)
    return joined(lhs) + ['='] + joined(rhs) + [';']


def joined(items):
    return [x for i, item in enumerate(items) for x in (([','] if i else []) + item)]


def temporary_print(xs, body):
    # Literal text, formatting options and ownership are checked in the
    # kernel. Rebuild the expression list from the actual capture slots.
    reason = 'temporary print capture order'
    args = components(xs[2:-2])
    start = body.index('print')
    require(body[start-1] == '.' and body[start+1] == '(', reason)
    fields = []
    for j, x in enumerate(body):
        if not x.startswith('__owned_value_') or body[j+1] != ':=':
            continue
        require(body[j+3] == f'__capture_{len(fields)}' and len(fields) < len(args), reason)
        arg = args[len(fields)]
        indirect = body[j+4] == '^'
        if indirect:
            require(len(arg) == 4 and arg[:2] == ['&', '('] and arg[-1] == ')', reason)
        else:
            require(len(arg) == 1, reason)
        fields.append('{' + arg[2 if indirect else 0] + '}')
    require(fields and len(fields) == len(args), reason)
    end = body.index('end', start)
    return body[start-2:start+2] + ['f"' + ''.join(fields) + '"', ','] + body[end:end+5]


def formatted(xs, body):
    reason = 'format helper captures'
    require(xs[3] == '(' and xs[-2:] == [')', ';'], reason)
    args = components(xs[4:-2])
    require(all(len(a) == 4 and a[:2] == ['&', '('] and a[-1] == ')' for a in args), reason)
    fields = []
    for i, x in enumerate(body):
        if x != ':=' or not re.fullmatch('__owned_value_[0-9]+', body[i - 1]):
            continue
        field = body[i + 1 : body.index(';', i)]
        captures = [j for j, v in enumerate(field) if v.startswith('__capture_')]
        for j in reversed(captures):
            require(
                re.fullmatch('__capture_[0-9]+', field[j])
                and field[j - 1] == '('
                and field[j + 1 : j + 3] == ['^', ')'],
                reason,
            )
            index = int(field[j][10:])
            require(index < len(args), reason)
            field[j - 1 : j + 3] = [args[index][2]]
        require(field and all(v.isidentifier() or v in ('(', ')') or v.isdecimal() for v in field), reason)
        fields.append('{' + ' '.join(field) + '}')
    # Literal bytes are checked by ThorLibrary. Only interpolated expressions
    # carry references, and they retain their actual evaluation order here.
    require(fields and len(fields) == body.count('write_spec'), reason)
    return xs[:2] + ['f"' + ''.join(fields) + '"', ';']


def checked_callback(xs):
    reason = 'checked callback forwarding'
    require(xs.count('checked_callback') == 1, reason)
    i = xs.index('checked_callback')
    require(
        i >= 2
        and xs[i - 2 : i + 2] == ['__pure', '.', 'checked_callback', '(']
        and xs[i + 3 : i + 5] == [')', '(']
        and xs[i + 6 : i + 8] == [')', ';'],
        reason,
    )
    name, arg = xs[i + 2], xs[i + 5]
    if xs[0] != 'return':
        require(xs[-8:-3] == [arg, ',', name, ')', ';'], reason)
    return ['return', name, '(', arg, ')', ';']


def switch_view(xs, helpers, owned, constants=()):
    """Recover actual selector reads, bounds, calls and result literals.
    The separate unreachable type-checking switch never executes.
    """
    reason = 'switch selector or arm'
    if not owned:
        require(xs[0] == '{', reason)
        xs = xs[1:]
    saved = xs[0]
    require(saved.startswith('__owned_switch_selector_') and xs[1] == ':=' and ';' in xs[2:], reason)
    selector = path_operands(xs[2:xs.index(';', 2)], helpers, constants)
    i = xs.index('switch', xs.index('switch') + 1) + 2
    result = (['return'] if owned else []) + ['switch', *selector, '{']
    while xs[i] == 'case':
        j = xs.index(':', i)
        result.append('case')
        for ordinal, test in enumerate(components(xs[i+1:j]) if i+1 < j else []):
            if ordinal:
                result.append(',')
            require(test[:4] == ['(', '(', saved, ')'] and test[5] == '(' and test[-2:] == [')', ')'], reason)
            if '&&' in test:
                k = test.index('&&')
                require(test[4] == '>=' and test[k+1:k+6] == ['(', saved, ')', '<', '('], reason)
                result.extend(test[6:k-1] + ['..<'] + test[k+6:-2])
            else:
                result.extend([test[4]] + test[6:-2])
        result.append(':')
        if owned:
            helper = helpers.pop(xs[j+4], None)
            require(helper and helper[0] == 'owned-format' and helper[1].count('buffer_write_string') == 1,
                    'switch result requires a unique literal formatter')
            buf = helper[1]
            result.extend(['f' + buf[buf.index('buffer_write_string') + 5], ';'])
            i = xs.index('}', j) + 2
        else:
            i = xs.index(';', j) + 1
            result.extend(xs[j+1:i])
    require(xs[i:] == ['}', ';', '}', ';'], reason)
    return result + ['}', ';']


def constant_switch_view(xs):
    # Each nested "when" tests the same literal. Only one comparison per
    # branch is accepted here. The kernel checks the full conditional.
    reason = 'compile-time comparison switch'
    selector, arms = None, []
    i = 3
    while xs[i] == '(':
        require(xs[i+2:i+9] == ['when', '(', 'true', 'when', '(', '(', '('], reason)
        j = xs.index(')', i + 9)
        value = xs[i+9:j]
        require(value and (selector is None or value == selector), reason)
        selector = value
        k = xs.index(')', j + 3)
        require(xs[k:k+7] == [')', ')', ')', 'else', 'false', ')', 'else'], reason)
        arms.extend(['case', xs[j+1]] + xs[j+3:k] + [':', xs[i+1], ';'])
        i = k + 7
    require(selector and xs[i].startswith('"'), reason)
    return xs[:2] + ['#', 'switch'] + selector + ['{'] + arms + ['case', ':', xs[i], ';', '}', ';']


def comparison_switch(parts):
    """The selector is evaluated at the call, not read from the helper's local."""
    reason = 'comparison switch capture'
    require(
        len(parts) >= 8
        and [r for r, _ in parts[:4]] == ['helper', 'selector', 'unreachable-check', 'dispatch']
        and [r for r, _ in parts[-3:]] == ['default', 'helper-end', 'switch-return'],
        reason,
    )
    helper, selector, call = parts[0][1][0], parts[1][1], parts[-1][1]
    require(
        selector[1:] == [':=', '(', '__capture_0', ')', ';']
        and call[:3] == ['return', helper, '(']
        and call[4:] == [',', 'int', ')', ';'],
        reason,
    )
    result = ['switch', call[3], '{']
    for role, arm in parts[4:-3]:
        require(
            role == 'case' and arm[:5] == ['case', '(', '(', selector[0], ')'] and arm.count('return') == 1,
            reason,
        )
        j = arm.index('return')
        require(arm[6] == '(' and arm[j - 3 : j] == [')', ')', ':'], reason)
        result.extend(['case', arm[5]] + arm[7 : j - 3] + [':'] + arm[j + 1 :])
    default = parts[-3][1]
    require(default[:3] == ['case', ':', 'return'], reason)
    return result + ['case', ':'] + default[3:] + ['}', ';']


def result_witness(words):
    return (
        '__meta . type_proc_return_type ( type_of ( __meta . procedure_of ('.split()
        + words
        + [')', ')', ',', '0', ')']
    )


def dependent_projection(xs, helpers, spread):
    reason = 'dependent type witness'
    helper = helpers.pop(xs[2], None)
    require(helper and helper[0] == 'result-helper' and helper[1].count('return') == 1, reason)
    body = helper[1]
    callee = body[body.index('return') + 1]
    args = components(xs[4:-2])
    generic = '__Callback_1' in body
    require(len(args) == 4 + int(generic) and len(args[-2]) == 1, reason)
    out, jobs, cb, proof = args[0], args[1], args[-2], args[-1]
    actual = ['type_of', '(', '('] + jobs + [')'] + (['[', '0', ']'] if spread else []) + [')', '{', '}']
    call = cb + ['('] + (['**'] if spread else []) + actual + [')']
    query = result_witness(call)
    if out[:2] == ['struct', '{']:
        require(out[-3:] == [',', ';', '}'], reason)
        columns = components(out[2:-3])
        require(len(columns) >= 2, 'expected packed results')
        for j, col in enumerate(columns):
            require(col[1:] == [':'] + query[:-2] + [str(j), ')'], 'result ordinal')
    else:
        require(out == query, reason)
    use = cb
    if generic:
        proc_type = ['type_of', '(', '__meta', '.', 'procedure_of', '('] + call + [')', ')']
        require(args[2] == proc_type, 'callback specialization witness')
        use = ['cast', '('] + proc_type + [')', 'nil']
    require(proof == result_witness([callee, '('] + jobs + [','] + use + [','] + out + [')']), reason)
    return xs[:2] + [callee, '('] + jobs + [','] + cb + [')', ';']


def capture_result(xs, helpers):
    reason = 'status result capture'
    cut = xs.index(':=')
    wrap = xs[cut + 1] == '('
    name = xs[cut + 1 + int(wrap)]
    require(name in helpers and name.startswith('__or_panic_'), reason)
    kind, body = helpers.pop(name)
    require(kind == 'status-helper' and body.count(':=') == 1, reason)
    a = body.index(':=')
    require(body[a + 2 : a + 8] == ['(', '(', '__capture_0', '^', ')', ')'], reason)
    f = body[a + 1]
    args = components(xs[cut + 3 + int(wrap) : -2 - int(wrap)])
    require(len(args) == 2 + cut // 2 and args[0][::3] == ['&', ')'] and args[0][1] == '(', reason)
    call = [f, '(', args[0][2], ')']
    require(all(part == result_witness(call)[:-2] + [str(j), ')'] for j, part in enumerate(args[1:])), reason)
    return xs[: cut + 1 + int(wrap)] + call + ['or_panic'] + xs[-1 - int(wrap) :]


def slice_builder(xs, helpers):
    reason = 'slice builder captures'
    require(
        xs[2] in helpers and xs[3:6] == ['(', '&', '('] and xs[7:12] == [')', ',', '[', ']', 'type_of'],
        reason,
    )
    kind, body = helpers.pop(xs[2])
    require(kind == 'slice-builder' and body.count('for') == 1, reason)
    i = body.index('for')
    require(
        body[i + 2 : i + 12]
        == ['in', '(', '__capture_0', '^', ')', '{', '__comprehension', '.', 'append_one', '('],
        reason,
    )
    end = body.index(';', i)
    args = components(body[i + 12 : end] + ['}'])
    require(len(args) == 3 and args[0][0] == '&' and args[1][0] == body[i + 1], reason)
    return xs[:2] + ['['] + args[1] + body[i : i + 3] + [xs[6], ']', ';']


def record_operation(xs, helpers):
    # The kernel has checked every projection, result label and temporary.
    # Recover the operands and operator from Odin for the resolution pass.
    update = xs[0] == '{'
    if update:
        require(len(xs) == 25 and xs[2:5] == [':=', '&', '('] and xs[7:8] == [';'], 'record place')
        x, y, helper, head = xs[5], xs[10], xs[15], []
    else:
        require(len(xs) >= 7 and xs[-6] == '(' and xs[-4] == ',' and xs[-2:] == [')', ';'], 'record call')
        x, y, helper, head = xs[-5], xs[-3], xs[-7], xs[:-7]
    require(helper in helpers, 'record helper missing')
    kind, body = helpers.pop(helper)
    require(kind == 'fields-helper', 'record helper type')
    ops = {w for w in body if w in ('+', '-', '*')}
    require(len(ops) == 1, 'mixed record operations')
    return [*head, x, ops.pop() + ('=' if update else ''), y, ';']


def integer_power(xs, update):
    """Recover only executed argument positions. The checked ledger
    independently requires both copies of the unevaluated witness."""

    def operand(arg):
        require(arg[:2] == ['(', 'type_of'] and arg[-1:] == [')'], 'power conversion')
        depth = 0
        for pos, t in enumerate(arg):
            depth += (t == '(') - (t == ')')
            if not depth:
                require(arg[pos + 1 : pos + 2] == ['('] and pos + 3 < len(arg), 'power cast')
                return read(arg[pos + 2 : -1])
        raise Outside('unclosed power conversion')

    def read(tokens):
        if tokens[:4] == ['__numeric', '.', 'power', '('] and tokens[-1:] == [')']:
            pair = components(tokens[4:-1])
            require(len(pair) == 2, 'power arity')
            return operand(pair[0]) + ['**'] + operand(pair[1])
        if tokens[:2] == ['(', '('] and tokens[3:6] == [')', 'when', '(']:
            require(
                tokens[6:12] == ['type_of', '(', '__default_value', '(', '(', '('],
                'folded power type witness',
            )
            depth = 0
            for i in range(12, len(tokens)):
                t = tokens[i]
                if t == ')' and not depth:
                    require(tokens[i : i + 3] == [')', '+', '('], 'missing power operand')
                    for j in range(i + 3, len(tokens)):
                        t = tokens[j]
                        if t == ')' and not depth:
                            return read(tokens[12:i]) + ['**'] + read(tokens[i + 3 : j])
                        depth += (t == '(') - (t == ')')
                    break
                depth += (t == '(') - (t == ')')
            raise Outside('missing closed power witness')
        if tokens[:1] == ['-']:
            return ['-'] + read(tokens[1:])
        if tokens[:1] == ['('] and tokens[-1:] == [')']:
            return ['('] + read(tokens[1:-1]) + [')']
        return tokens

    if update:
        require(
            xs[:1] == ['{'] and xs[2:5] == [':=', '&', '('] and xs[6:8] == [')', ';'] and xs[15] == '=',
            'power place',
        )
        return [xs[5], '**='] + read(xs[16 : xs.index(';', 16)]) + [';']
    cut = 1 if xs[0] == 'return' else 2
    return xs[:cut] + read(xs[cut:-1]) + [';']


def projection(project, key):
    plan = project.plans[key]
    path, raw, front, out = project.pairs[key]
    parts = project.evidence[key].get('accounting')
    require(parts, 'resolution projection requires whole-project accounting')
    tokens, erased, sizes = [], set(), {}
    # Permit bare names only as candidate constants. Binding, visibility
    # and type are independently resolved in the projected target tree.
    constants = set()
    if 'index-constant' in plan.families:
        constants = {a.text for a, b in zip(plan.target, plan.target[1:]) if b.text == '::'}
    helpers, slot, owner = {}, None, None
    pending_call, classifier = None, []
    depth = 0
    aliases, imports, checked = set(), {}, set()
    intrinsic = '"__thor_project:' + plan.runtime_dir + '/intrinsics"'
    basic = '"__thor_project:' + plan.runtime_dir + '/basic"'
    pinned = plan.runtime_dir and 'basic/basic.thor' in project.trusted
    for part in parts['target']:
        role = part['role']
        if role not in ('import', 'qualify-import', 'checked-package'):
            continue
        first, last = part['tokens']
        decl = [t.text for t in plan.target[first:last]]
        require(len(decl) in (3, 4) and decl[0] == 'import' and decl[-1] == ';', 'package import')
        path_token = decl[-2]
        if role == 'checked-package':
            require(
                part['kind'] == 'generated'
                and len(decl) == 4
                and pinned
                and path_token == basic
                and re.fullmatch('__checked_package_[0-9]+', decl[1]),
                'unreviewed default package',
            )
            checked.add(decl[1])
        else:
            alias = decl[1] if len(decl) == 4 else path_token[1:-1].rsplit('/', 1)[-1].split(':')[-1]
            require(alias not in imports, 'ambiguous package qualifier')
            imports[alias] = path_token
            if re.fullmatch('__import_[0-9]+', alias) and part['kind'] in ('rewrite', 'generated'):
                aliases.add(alias)
    query = [key for key, value in imports.items() if value == intrinsic]
    lifted = {}
    repeats = {}
    for part in parts['target']:
        if part['role'] == 'default-comparator':
            a, b = part['tokens']
            decl = [t.text for t in plan.target[a:b]]
            require(
                decl[0] not in lifted and decl[1:4] == ['::', 'proc', '('] and decl.count('$') == 1,
                'comparator helper identity',
            )
            lifted[decl[0]] = decl
        if part['role'] == 'repetition-helper':
            a, b = part['tokens']
            line = [t.text for t in plan.target[a:b]]
            marker = line.index('<count>')
            text, n = line[5:marker], line[marker + 1 : -2]
            name = line[1]
            require(name not in repeats and len(n) == 1 and line[4] == '<base>', 'constant repetition helper')
            swapped = name.split('_')[-2] == line[3]
            # The helper ledger is in dependency order. Consume each
            # child at its single syntactic use before projecting the parent.
            base = []
            for token in text:
                if token.startswith('__repeat_'):
                    require(token in repeats, 'missing or shared repetition child')
                    base.extend(repeats.pop(token))
                else:
                    base.append(token)
            repeats[name] = n + ['*'] + base if swapped else base + ['*'] + n
    caller_roles = {'caller-text', 'caller-location', 'caller-heading'}
    caller_parts = [part for part in parts['source'] if part['role'] in caller_roles]
    for part in parts['target']:
        role = part['role']
        if role == 'using-feature' and part['kind'] == 'inherited':
            # A file directive cannot be re-tokenized as a declaration.
            # Its exact presence on both sides is checked in File.render.
            continue
        if role in PRIVATE and part['kind'] in ('generated', 'trusted'):
            continue
        i, j = part['tokens']
        xs = [t.text for t in plan.target[i:j]]
        if (
            role
            in (
                'typed-bound',
                'fields-helper',
                'high-helper',
                'index-helper',
                'path-helper',
                'cell-helper',
                'optional-helper',
                'range-builder',
                'slice-builder',
                'status-helper',
                'owned-format',
                'integer-operator',
                'range-helper',
                'result-helper',
                'materialize',
            )
            and part['kind'] == 'generated'
        ):
            require(xs and xs[0] not in helpers, 'duplicate helper identity')
            helpers[xs[0]] = (role, xs)
            continue
        if role == 'default-comparator':
            continue
        if role == 'comparator-signature':
            require(xs.count('proc') == 2, 'missing comparator type')
            i = xs.index('proc', 3)
            end = xs.index('bool', i) + 1

            def body(h):
                match = h.index('$')
                return h[2:match] + h[match + 1 : -1]

            # Identical callback types do not identify the default body.
            # Follow the declaration + formal pair, then verify its type.
            key_ = comparator_id(xs[0], xs[i - 2])
            require(key_ in lifted and xs[i - 1] == ':', 'unbound default comparator')
            selected = body(lifted[key_])
            require(selected[: end - i] == xs[i:end], 'default comparator type mismatch')
            xs = xs[: i - 1] + [':='] + selected + xs[end:]
        elif role == 'supply-comparator':
            require(
                xs[-3] in lifted
                and xs[-3] == comparator_id(xs[2], xs[-5])
                and xs[-6] == ','
                and xs[-4] == '='
                and xs[-2:] == [')', ';'],
                'default argument use',
            )
            xs = xs[:-6] + xs[-2:]
        if role == 'repetition-helper':
            continue
        if role == 'constant-text':
            recovered = []
            for x in xs:
                if x in repeats:
                    recovered += repeats.pop(x)
                else:
                    recovered.append(x)
            xs = recovered
        if role in ('format-scope', 'print-scope') and part['kind'] == 'generated':
            calls = [x for x in xs if x.startswith('__fstring_expression_')]
            require(len(calls) == 1 and calls[0] not in helpers, 'temporary expression')
            helpers[calls[0]] = (role, xs)
            continue
        if role == 'capture-allocator' and part['kind'] == 'generated':
            require(
                slot is None and xs[1:6] == [':=', 'context', '.', 'allocator', ';'] and xs[-2] == xs[0],
                'scoped allocator',
            )
            slot = xs[6]
            continue
        if role == 'release-final-slot' and part['kind'] == 'trusted':
            require(
                owner
                and xs
                == [
                    'defer',
                    '{',
                    '__scoped',
                    '.',
                    'cleanup',
                    '(',
                    '&',
                    owner,
                    ',',
                    slot,
                    '^',
                    ')',
                    ';',
                    '}',
                    ';',
                ],
                'scoped release slot',
            )
            slot = owner = None
            continue
        if role == 'checked-package':
            continue
        if role == 'helper' or classifier:
            classifier.append((role, xs))
            if role != 'switch-return':
                continue
            xs = comparison_switch(classifier)
            classifier = []
        elif role == 'scalar-identity':
            # Extract the promoted value itself, after the deferred copy.
            i = xs.index('{', xs.index('}') + 1)
            require(xs[i+2] == '=' and xs[i+4:i+6] == [';', 'return'], 'generic identity operand')
            xs = ['return', xs[i+3], ';']
        elif role == 'scalar-square':
            i = xs.index('__struct_generic_mul')
            x = xs[i + 2]
            j = len(xs) - 1 - xs[::-1].index('else')
            require(
                xs[i + 1 : i + 5] == ['(', x, ',', x] and xs[j + 1 : j + 4] == [x, '*', x],
                'generic multiplication operands',
            )
            xs = ['return', x, '*', x, ';']
        elif role in ('forward', 'callback'):
            xs = checked_callback(xs)
            require(pending_call == xs[1], 'callback parameter and checked use differ')
            pending_call = None
        elif role in ('text-switch', 'statement-switch'):
            xs = switch_view(xs, helpers, role == 'text-switch', constants)
        elif role == 'constant-switch':
            xs = constant_switch_view(xs)
        elif role == 'iteration-array':
            require(xs[:1] == ['for'] and xs[-4:] == [';', '}', ')', '{'], 'literal iteration')
            xs = xs[:3] + ['['] + xs[xs.index('{')+1:-4] + [']', '{']
        elif role == 'compile-switch':
            numbers = [x for x in xs[2:] if x.isascii() and x.isdecimal()]
            require(len(numbers) == 5 and numbers[1] == numbers[4], 'compile-time switch shape')
            yes, selector, pattern, no, _ = numbers
            xs = xs[:2] + [
                '#',
                'switch',
                selector,
                '{',
                'case',
                pattern,
                ':',
                yes,
                ';',
                'case',
                ':',
                no,
                '}',
                ';',
            ]
        elif role in ('packed-call', 'dependent-call'):
            xs = dependent_projection(xs, helpers, role == 'packed-call')
        elif role == 'clone':
            require(xs[2:7] == ['=', 'pure', '.', 'clone', '('] and xs[8:10] == [')', ';'], 'pure clone')
            xs = ['return'] + xs[3:10]
        elif role == 'reconstruction':
            item = helpers.pop(xs[2], None)
            require(item and item[0] == 'materialize' and xs[3] == '(', 'reconstructed value')
            call = xs[14:-7]
            require(result_witness(call) == xs[4:-2], 'reconstruction type witness')
            xs = xs[:2] + call + [';']
        elif role == 'storage' and xs[0] in helpers:
            kind, body = helpers.pop(xs[0])
            require(
                kind == 'format-scope'
                and xs[1:4] == ['(', '&', '(']
                and xs[5:] == [')', ')', ';']
                and 'println' in body
                and body[body.index('println') - 2 : body.index('println')] == ['fmt', '.'],
                'temporary print capture',
            )
            xs = ['fmt', '.', 'println', '(', 'f"{' + xs[4] + '}"', ')', ';']
        elif role in ('condition', 'loop-test', 'value-read', 'indexed-write', 'indexed-slice'):
            xs = path_operands(range_guard(xs, helpers), helpers, constants)
        elif role == 'optional-list':
            xs = optional_result(xs, helpers)
        elif role in ('cell-check','cell-store','select-value'):
            xs = fixed_operands(xs, helpers)
            if role == 'select-value':
                require(xs[2:4] == ['(','('] and xs[-3:] == [')',')',';'], 'conditional delimiters')
                q, c = xs.index('?'), xs.index(':')
                require(xs[q-1:q+2] == [')','?','('] and xs[c-1:c+2] == [')',':','('], 'conditional arms')
                xs = xs[:2] + xs[4:q-1] + ['?'] + xs[q+2:c-1] + [':'] + xs[c+2:-3] + [';']
        elif role == 'subscript':
            lead = 1 if xs[0] == 'return' else 2
            require(len(xs) > lead + 2 and xs[lead] in helpers, 'missing subscript helper')
            kind, helper = helpers.pop(xs[lead])
            require(
                kind == 'index-helper' and xs[lead + 1] == '(' and xs[-2:] == [')', ';'],
                'wrong index invocation',
            )
            args = components(xs[lead + 2 : -2])
            require(len(args) == 3, 'missing index operand')

            def read(arg, capture):
                k = helper.index(capture, helper.index('{'))
                ref = helper[k + 1] == '^'
                if ref:
                    require(
                        len(arg) == 4 and arg[:2] == ['&', '('] and arg[-1] == ')', 'index reference capture'
                    )
                    return arg[2]
                require(len(arg) == 1, 'index value capture')
                return arg[0]

            base = read(args[0], '__capture_0')
            key = read(args[1], '__capture_1')
            require(
                args[2] == ['type_of', '(', '__sequence', '.', 'element', '(', base, ')', ')'],
                'index witness',
            )
            xs = xs[:lead] + [base, '[', key, ']', ';']
        elif role == 'slice-high':
            xs = high_view(xs, helpers)
        elif role == 'typed-loop':
            # Bound conversions are independent uses of the same local
            # helper. Recover the label, variable, type and both endpoints.
            k = xs.index('for')
            begin = k - 2 if xs[k - 1] == ':' else k
            lo, hi = xs[k + 3 : k + 9], xs[k + 10 : -1]
            require(
                len(lo) == len(hi) == 6
                and lo[:4] == hi[:4]
                and lo[0] in helpers
                and helpers[lo[0]][0] == 'typed-bound'
                and xs[k + 9] == '..<',
                'typed range helper or endpoints',
            )
            helpers.pop(lo[0])
            xs = xs[begin : k + 2] + [':', lo[2], 'in', lo[4], '..<', hi[4], '{']
        elif role == 'typed-end':
            require(xs == ['}', ';'] * 3, 'missing typed range scope')
            xs = xs[:2]
        elif role == 'fields':
            xs = record_operation(xs, helpers)
        elif role in ('integer-power', 'integer-power-update'):
            xs = integer_power(xs, role == 'integer-power-update')
        elif role in caller_roles:
            require(caller_parts and caller_parts[0]['role'] == role, 'caller metadata pairing')
            a, b = caller_parts.pop(0)['tokens']
            written = [t.text for t in plan.source[a:b]]
            if role == 'caller-heading':
                require([':=' if t == ':>' else t for t in written] == xs, 'caller heading changed')
                xs = [':>' if s == ':>' else t for s, t in zip(written, xs, strict=True)]
            else:
                # The full suffix was already compared with the independently
                # reconstructed captures in the ledger. Keep every actual
                # token from Odin, including any explicit metadata override.
                head = written[:-2]
                require(
                    written[-2:] == xs[-2:] == [')', ';']
                    and xs[: len(head)] == head
                    and len(xs) > len(written),
                    'caller argument list changed',
                )
                xs = xs[: len(head)] + xs[-2:]
        elif role in ('slice-clone', 'library-location') or (role == 'library-call' and '__source_runtime' in xs):
            xs = location_call(xs)
        elif role in ('owner', 'acquire'):
            require(owner is None and xs[1] == ':=', 'multiple scoped owners')
            if slot:
                owner = xs[0]
            if xs[2] in helpers:
                kind, body = helpers.pop(xs[2])
                require(kind == 'range-builder', 'expected range builder')
                xs = range_builder(xs, body)
        elif role == 'integer-literals':
            at = xs.index(':')
            require(xs[at:at+5] == [':', '__big', '.', 'Integer', '='], 'Integer declaration')
            calls = components(xs[at+5:-1])
            require(all(len(arg) == 6 and arg[:4] == ['__big', '.', 'literal_integer', '(']
                        and re.fullmatch('"[0-9]+"', arg[4]) for arg in calls), 'Integer literal')
            xs = xs[:at+1] + xs[at+3:at+5] + joined([[arg[4][1:-1]] for arg in calls]) + [';']
        elif role == 'integer-update':
            xs = integer_update(xs, helpers)
        elif role == 'integer-delete':
            require(len(xs) == 10 and xs[2] == 'compiler_delete', 'Integer release')
            xs = ['delete', '(', xs[6], ')', ';']
        elif role == 'temporary-print':
            entry = helpers.pop(xs[0], None)
            require(entry and entry[0] == 'print-scope', 'missing temporary print helper')
            xs = temporary_print(xs, entry[1])
        elif role == 'formatted-result':
            helper = helpers.pop(xs[2], None)
            require(helper and helper[0] == 'owned-format', 'format helper identity')
            xs = formatted(xs, helper[1])
        elif role == 'library-call' and '<basic-less>' in xs:
            # The linked ledger has checked the actual default declaration.
            # Project away only the tail bound through the pinned package.
            require(
                len(xs) > 12
                and xs[-8:-5] == [',', 'less', '=']
                and xs[-5] in checked
                and xs[-4:] == ['.', '<basic-less>', ')', ';']
                and xs.count('<basic-less>') == 1,
                'default comparator witness',
            )
            sites = [
                k
                for k, t in enumerate(xs)
                if t == 'sorted'
                and k >= 2
                and xs[k - 1 : k + 2] == ['.', 'sorted', '(']
                and imports.get(xs[k - 2]) == basic
            ]
            require(
                len(sites) == 1 and xs[sites[0] + 2 : -8].count('(') == xs[sites[0] + 2 : -8].count(')'),
                'sorted call qualifier',
            )
            xs = xs[:-8] + xs[-2:]
        elif role == 'status-bind':
            xs = capture_result(xs, helpers)
        elif role == 'slice-map':
            xs = slice_builder(xs, helpers)
        elif role == 'static-literal':
            require(
                xs[:7] == ['@', '(', 'static', ',', 'rodata', ')', ';'] and xs[8:10] == [':=', '['],
                'static literal',
            )
            xs = xs[7:]
        elif role == 'type-filter':
            require(xs.count('where') == 1 and xs[-2:] == [')', '{'], 'type predicate')
            k = xs.index('where')
            tail = xs[k + 2 : -2]
            require(xs[k + 1] == '(' and len(tail) % 10 == 9 and tail[4] in ('==', '!='), 'type comparisons')
            negative = tail[4] == '!='
            actual = tail[2]
            types = []
            for start in range(0, len(tail), 10):
                item = tail[start + 6]
                require(
                    tail[start : start + 9] == ['(', '(', actual, ')', tail[4], '(', item, ')', ')']
                    and (start == 0 or tail[start - 1] == ('&&' if negative else '||')),
                    'inconsistent type predicate',
                )
                if types:
                    types.append(',')
                types.append(item)
            xs = xs[: k + 1] + [actual, 'not_in' if negative else 'in', '[', *types, ']', '{']
        elif role in ('immutable', 'access-heading'):
            require('#' not in xs and ':>' not in xs, 'permission was retained')
        elif role == 'declaration' and part['kind'] == 'rewrite':
            require(xs[1:4] == ['::', 'proc', '('] and xs.count('proc') == 1, 'function type alias')
            # The linked declaration rule marks only fn as rewritten.
            xs[2] = 'fn'
        elif role == 'procedure' and part['kind'] == 'rewrite':
            require(
                xs[1:3] == ['::', 'proc'] and xs.count('proc') in (1, 2),
                'nested callable needs separate permission evidence',
            )
            if xs.count('proc') == 2:
                inner = xs.index('proc', 3)
                require(xs[inner - 1] == ':' and pending_call is None, 'nested callback permission')
                # The nested fn loses its tag in the ABI. Reintroduce it only
                # for the parameter received by the emitted checked call.
                pending_call = xs[inner - 2]
                xs[inner] = 'fn'
            if (
                xs[4:9] == [xs[4], ':', '[', ']', '$']
                and 'typeid' in xs
                and xs[-4:] == [')', '->', xs[-2], '{']
            ):
                tail = 5 if xs[-5] == ',' else 4
                require(
                    len(query) == 1
                    and xs[10:-tail] == [',', xs[11], ':', '$', xs[14], ',', '$', xs[-2], ':', 'typeid'],
                    'spread callback heading',
                )
                xs = (
                    xs[:-tail]
                    + [
                        '=',
                        query[0],
                        '.',
                        'result_type_of',
                        '(',
                        xs[11],
                        '(',
                        '**',
                        xs[9],
                        '{',
                        '}',
                        ')',
                        ')',
                    ]
                    + xs[-tail:]
                )
            elif xs[-5:] == ['typeid', ')', '->', xs[-2], '{'] and xs[-2] not in ('int', 'bool'):
                require(
                    len(query) == 1
                    and len(xs) == 22
                    and xs[4:7] == [xs[4], ':', '$']
                    and xs[8:12] == [',', xs[9], ':', '$']
                    and xs[13:19] == [',', '$', xs[-2], ':', 'typeid', ')'],
                    'dependent heading',
                )
                # Recover the type expression from the actual type variables
                # and checked witness. Never execute the call in the default.
                xs = (
                    xs[:-4]
                    + ['=', query[0], '.', 'result_type_of', '(', xs[9], '(', xs[7], '{', '}', ')', ')']
                    + xs[-4:]
                )
            else:
                erased.add(xs[0])
        elif role in ('import', 'qualify-import'):
            prefix = '"__thor_project:' + project.root + '/'
            if (
                plan.runtime_dir
                and 'basic/basic.thor' in project.trusted
                and xs[-2] == '"__thor_project:' + plan.runtime_dir + '/basic"'
            ):
                xs[-2] = '"thor:basic"'
            elif xs[-2] == intrinsic and 'intrinsics/intrinsics.thor' in project.trusted:
                xs[-2] = '"thor:intrinsics"'
            elif xs[-2].startswith(prefix):
                relative = posixpath.relpath(xs[-2][len(prefix) : -1], str(PurePosixPath(key).parent))
                xs[-2] = '"' + relative + '"'
            require('__thor_project:' not in xs[-2], 'generated package import')
        elif role == 'qualified-fold' and part['kind'] == 'rewrite':
            args = components(xs[4:-2])
            require(args and xs[3] == '(' and xs[-2:] == [')', ';'], 'qualified call')
            calls = []
            for arg in args:
                actual, value = phase_call(['out', ':=', *arg, ';'])
                require(value is not None, 'expected folded argument')
                if calls:
                    calls.append(',')
                calls.extend(actual[2:-1])
            xs = xs[:4] + calls + xs[-2:]
        elif role == 'phase' and part['kind'] == 'rewrite':
            xs, size = phase_call(xs)
            if depth == 0 and xs[1] == '::' and size is not None:
                require(xs[0] not in sizes, 'ambiguous constant declaration')
                sizes[xs[0]] = size
        elif role == 'infer-array':
            # ThorLibrary.arrayWords requires the count and type witness.
            # Retain only the actual initializer items in the name view.
            start = xs.index('{')
            require(xs[-4:] == [';', '}', ')', ';'], 'array initializer')
            xs = xs[:2] + ['['] + xs[start + 1 : -4] + [']', ';']
        elif part['kind'] != 'inherited':
            require(
                role
                in (
                    'constant-text',
                    'comparator-signature',
                    'supply-comparator',
                    'formula',
                    'implicit-return',
                    'return',
                    'library-call',
                    'storage',
                    'condition',
                ),
                'needs site correspondence for ' + role,
            )
        permitted = aliases if role in ('import', 'qualify-import', 'library-call', 'condition', 'temporary-print') else ()
        require(
            not any(x.startswith('__') and x not in permitted for x in xs),
            'generated identifier in user expression',
        )
        tokens.extend(x for j, x in enumerate(xs) if x != ';' or xs[j + 1 : j + 2] != ['}'])
        depth += xs.count('{') - xs.count('}')
        require(depth >= 0, 'unbalanced projected body')
        if role == 'end':
            require(pending_call is None, 'unmatched callback permission')
    require(
        not caller_parts
        and not repeats
        and not classifier
        and pending_call is None
        and depth == 0
        and not helpers
        and slot is None,
        'unclosed projected body or unclaimed helper',
    )
    return (path, raw, front, ' '.join(tokens)), erased, sizes


def read_pair(compiler, units, projected=()):
    before, after = {}, {}
    with tempfile.TemporaryDirectory(prefix='thor-resolve-') as tmp:
        root = Path(tmp).resolve()
        origins = {}
        for key, (path, raw, frontend, odin) in units.items():
            before[key] = Tree(path, raw.encode(), frontend).check()
            p = (root / key).with_suffix('.thor' if key in projected else '.odin')
            p.parent.mkdir(exist_ok=True, parents=True)
            require(p not in origins, 'two inputs share the same projected path')
            origins[p] = key
            p.write_bytes(odin.encode())
        proc = subprocess.run(
            [str(compiler.resolve()), 'ast', str(root)], cwd=root, capture_output=True, timeout=120
        )
        if proc.returncode:
            raise Outside('native parse needs additional project configuration')
        for s in json.loads(proc.stdout)['sources']:
            path = Path(s['path'])
            if not path.is_relative_to(root):
                continue
            key = origins.get(path)
            match(key in units and key not in after, 'unexpected native resolution unit')
            match(not s['frontend']['excluded'], f'target excluded {key}')
            after[key] = Tree(path, path.read_bytes(), s['frontend']).check()
        match(before.keys() == after.keys(), 'target resolution unit set differs')
    return Workspace(before, EXPOSED), Workspace(after, EXPOSED)


# Qualified names only. This list must not expand wildcard selection.
QUALIFIED = {'thor:big::' + x for x in (
    'Integer Rational Error parse_integer parse_rational from_integer fraction clone '
    'numerator denominator set_fraction try_set_fraction destroy is_zero equal to_string'
).split()} | {
    'thor:pure::clone',
    'thor:intrinsics::result_type_of',
    'core:os::read',
    'core:os::stdin',
    'core:os::read_entire_file',
    'core:sys/info::cpu_core_count',
    'core:strings::fields_iterator',
    'core:math/rand::shuffle',
    'thor:app::resource_path',
    'core:slice::clone',
    'core:slice::sort_by',
}


QUALIFIED.update(enum + '.' + name for enum, names in ENUM_MEMBERS.items() for name in names)


def library(key):
    return key in QUALIFIED or key.partition('::')[2] in EXPOSED.get(key.partition('::')[0], ())


class Side:
    def __init__(self, ws, arch):
        self.types = Types(ws, arch)
        self.calls = Calls(self.types)
        self.ws = ws
        self.fields = {}
        self.evidence = set()
        self.lengths = {}
        self.reads = {}
        self.checked_reads = set()

    def expected(self, u, i):
        n = u.ns[i]
        p = n['parent']
        k = u.kinds[p]
        if k == 'Paren' or (k == 'Ternary' and i in (u.role(p, 'x'), u.role(p, 'y'))):
            return self.expected(u, p)
        if k == 'Assignment':
            lhs, rhs = (u.ns[p]['lists'][key] for key in ('lhs', 'rhs'))
            require(len(lhs) == len(rhs), 'assignment needs one operand per target')
            positions = [j for j, pos in enumerate(rhs) if u.child(p, pos) == i]
            require(len(positions) == 1, 'expected a right-hand operand')
            return self.calls.infer(u, u.child(p, lhs[positions[0]]))
        if k == 'Binary' and u.ns[p]['op'] in ('==', '!='):
            other = u.role(p, 'left' if u.role(p, 'right') == i else 'right')
            return self.calls.infer(u, other)
        if (
            k in ('Index', 'Call')
            or k == 'FieldValue'
            and (u.role(p, 'field') == i or u.kinds[u.ns[p]['parent']] == 'Call')
        ):
            return self.calls.expected_enum(u, i)
        if k == 'Compound':
            node = u.role(p, 'type')
            record = (self.types.read(u, node) if node is not None else self.expected(u, p)).body()
            if record.kind == 'header' and record.args[0] == 'slice':
                return record.args[2]
            if record.kind in ('fixed', 'inlineBuffer', 'indexed'):
                return record.args[1]
            require(record.kind == 'structureOf', 'contextual aggregate')
            choices = list(record.args[0].fields())
            require(len(choices) == len(u.ns[p]['lists']['elems']), 'record literal arity')
        elif k == 'FieldValue' and u.role(p, 'value') == i:
            record = u.ns[p]['parent']
            require(u.kinds[record] == 'Compound', 'field outside literal')
            node = u.role(record, 'type')
            ty = self.types.read(u, node) if node is not None else self.expected(u, record)
            name = u.ns[u.role(p, 'field')]['name']
            choices = self.types.member(ty, name, direct=True)
            require(len(choices) == 1, 'record initializer field')
            return choices[0][1]
        elif k == 'Return':
            proc = u.ancestor(p, {'Procedure'})
            require(proc >= 0, 'contextual return')
            sig = u.role(proc, 'type')
            choices = self.types.field_types(u, u.role(sig, 'results'))
        elif k == 'FallbackList':
            choices = list(enumerate(self.calls.results(u, u.ns[p]['parent'])))
        else:
            raise Outside('contextual selector needs an expected type')
        positions = u.ns[p]['lists'][{'Return': 'values', 'Compound': 'elems', 'FallbackList': 'args'}[k]]
        indices = [j for j, pos in enumerate(positions) if u.child(p, pos) == i]
        require(len(indices) == 1 and indices[0] < len(choices), 'contextual position')
        return choices[indices[0]][1]

    def contextual(self, u, i):
        p = u.ns[i]['parent']
        implicit = u.kinds[p] == 'ImplicitSelector'
        direct = u.kinds[p] == 'FieldValue'
        name = u.ns[i]['name']
        if direct:
            literal = u.ns[p]['parent']
            node = u.role(literal, 'type')
            ty = self.types.read(u, node) if node is not None else self.expected(u, literal)
        elif implicit:
            ty = self.expected(u, p)
        else:
            receiver = u.role(p, 'expr')
            enum = self.calls.enum_receiver(u, receiver)
            if enum is not None:
                ty = enum
                implicit = True
            else:
                ty = self.calls.infer(u, receiver)
        ty = self.types.receiver(ty)
        if not implicit:
            found = self.types.member(ty, name, direct=direct)
            require(len(found) == 1, f'source byte {u.ns[i]["start"]}, missing or ambiguous field {name}')
            route, result = found[0]
            label = json.dumps(name, ensure_ascii=False)
            path = json.dumps(route, ensure_ascii=False)
            # The recursion budget derives from the supplied finite record
            # tree. Exhaustion means no proof, never absence of a candidate.
            fuel = ty.lean().count('(.structureOf ') + 1
            self.evidence.add(
                f'ThorIdentity.fieldProof {ty.lean()} {label} {str(direct).lower()} {fuel} {path} {result.lean()}'
            )
            identity = 'field/' + ty.lean() + '/' + path
            self.fields[identity] = result
            return Use(name, u.ns[i]['start'], ((Binding(name, identity),),))
        if ty.kind == 'external':
            key = ty.args[0]
            require(name in ENUM_MEMBERS.get(key, ()), f'unreviewed external enumerator {key}.{name}')
            return Use(name, u.ns[i]['start'], ((Binding(name, key + '.' + name),),))
        require(ty.kind == 'named' and ty.body().kind == 'enumeration', 'expected an enumeration')
        decl = self.ws.definitions[ty.args[0]]
        unit = self.ws.units[decl.unit]
        scope = unit.child(decl.owner, unit.ns[decl.owner]['lists']['values'][decl.ordinal])
        name = u.ns[i]['name']
        # Visibility is determined by the containing type, even when
        # its definition occurs textually after this use or in another file.
        members = tuple(type(x)(x.name, x.key) for x in unit.frames[scope].get(name, ()))
        return Use(name, u.ns[i]['start'], (members,))

    def bind_projection(self, key):
        ty, path, result = self.calls.projected(key)
        steps = ty.lean().count('(.structureOf ') + 1
        self.evidence.add(
            f'ThorIdentity.fieldProof {ty.lean()} {json.dumps(path[-1], ensure_ascii=False)} false {steps} {json.dumps(path, ensure_ascii=False)} {result.lean()}'
        )
        self.fields[key] = result

    def measure(self, ty):
        # Size is a separate obligation from identity. Require the two
        # models to agree even when the representation is still open.
        try:
            width, align = ty.layout(self.types.word)
        except Outside as error:
            if not str(error).startswith('layout needs a closed type, found '):
                raise
            expected = 'none'
        else:
            expected = f'some ⟨{width},{align}⟩'
        self.evidence.add(f'decide (ThorIdentity.layout {self.types.word} {ty.lean()} = {expected})')

    def binding_type(self, key):
        if key in self.fields:
            return self.fields[key]
        u, node, value = self.calls.value(key)
        component = self.calls.component(key, u, node, value)
        if component is not None:
            return component
        if u.kinds[node] == 'EnumType':
            return self.types.named(u.container[node])
        if u.kinds[node] == 'PolyType':
            return self.types.read(u, node)
        if u.kinds[node] == 'Range':
            return self.calls.range_type(u, node, self.ws.definitions[key].ordinal)
        if u.kinds[node] == 'Declaration' and u.role(node, 'type') is not None and u.ns[node]['mutable']:
            return self.types.read(u, u.role(node, 'type'))
        params = self.types.constructor(key)
        if params:
            return self.types.named(key, tuple(shape('variable', x) for x in params))
        if value is not None and u.kinds[value] == 'ProcedureGroup':
            raise Outside('overload set requires a call site')
        if value is not None and u.kinds[value] in (
            'Procedure',
            'Compound',
            'Literal',
            'CompileSwitchExpr',
            'Unary',
            'Binary',
            'Paren',
        ):
            return self.calls.infer(u, value)
        if (
            value is not None
            and u.kinds[value] in ('Call', 'Run', 'Runtime')
            and u.role(node, 'type') is None
        ):
            return self.calls.infer(u, value)
        if u.ns[node]['kind'] == 'Declaration' and not u.ns[node]['mutable']:
            if value is not None and u.scope[node] and u.kinds[value] in ('Ident', 'Selector', 'Index'):
                # A local value constant may alias another constant. Follow
                # its resolved initializer, never a same-spelled global.
                return self.calls.infer(u, value)
            return self.types.named(key)
        typ = u.role(node, 'type')
        if typ is not None:
            return self.types.read(u, typ)
        return self.calls.infer(u, value)

    def fixed_value(self, t, *, allow_inline=False):
        # Only the separate boundary check reads live lengths at an exit.
        # A whole body still needs a witness for every change of length.
        if t.kind in ('alias', 'named', 'specialization', 'structureOf', 'fixed') or (
                allow_inline and t.kind == 'inlineBuffer'):
            return self.fixed_value(t.args[-1], allow_inline=allow_inline)
        if t.kind == 'field':
            return t.args[0] not in ('', '_') and all(
                self.fixed_value(part, allow_inline=allow_inline) for part in t.args[1:])
        if t.kind == 'atom':
            return t.args[0] in ('int','uint','rune','bool') or re.fullmatch(r'[iu](8|16|32|64|128)', t.args[0])
        return t.kind in ('empty', 'enumeration')

    def value_results(self, u, procedure):
        signature = u.role(procedure, 'type')
        result = u.role(signature, 'results')
        if result is None or u.kinds[result] != 'Fields':
            return None
        entries = self.types.field_types(u, result)
        if not any(x for x, _ in entries):
            return None
        require(all(x not in ('', '_') for x, _ in entries) and len({x for x, _ in entries}) == len(entries),
                'expected distinct named results')
        # Generic packers can name the components of an explicit result
        # without ever using a result variable. Their names remain part of
        # the signature, but they need no implicit copy from a local place.
        if any(t.kind == 'variable' for _, t in entries):
            body = u.role(procedure, 'body')
            statements = [i for i in u.children[body] if u.kinds[i] != 'Comment']
            if len(statements) == 1 and u.kinds[statements[0]] == 'Return':
                ret = u.ns[statements[0]]
                rhs = [w.text for w in u.t.between(ret['start'], ret['end']) if w.text not in ('return', ';')]
                if rhs and not {x for x, _ in entries}.intersection(rhs):
                    return None
        for x, ty in entries:
            require(self.fixed_value(ty), f"named result '{x}' needs a fixed value layout without owned or borrowed storage")
        return fields(entries)

    def result_frames(self, u):
        for i, kind in enumerate(u.kinds):
            if kind == 'Procedure' and i not in u.t.synthetic:
                result = self.value_results(u, i)
                if result is not None:
                    yield result

    def initializers(self, u):
        for i, kind in enumerate(u.kinds):
            if kind == 'Compound' and i not in u.t.synthetic and u.role(i, 'type') is not None:
                yield self.calls.infer(u, i)

    def array_lengths(self, u):
        """Collect the actual type sites, including unused local arrays.
        Keep closed arithmetic in the Lean witness even after type inference
        has reduced it to a number.
        """
        for i, kind in enumerate(u.kinds):
            if kind != 'ArrayType' or i in u.t.synthetic:
                continue
            bound = u.role(i, 'len')
            if bound is None or u.kinds[bound] not in ('Ident', 'PolyType', 'Binary', 'Unary', 'Paren'):
                continue
            ty = self.types.read(u, i)
            if ty.kind == 'indexed':
                continue
            if ty.kind == 'fixed':
                ty = shape('computed', self.types.length_expression(u, bound), ty.args[1])
            n = u.ns[bound]
            tokens = tuple(w.text for w in u.t.between(n['start'], n['end']))
            proc = u.container.get(u.ancestor(i, {'Procedure'}))
            value = ty.subst({})
            self.evidence.add(f'ThorIdentity.equal emptyEnv emptyEnv {ty.lean()} {value.lean()}')
            self.measure(value)
            if not closed(value):
                require(proc is not None, 'open length outside a procedure')
                self.lengths.setdefault(proc, []).append(ty)
            yield proc, tokens, ty

    def array_reads(self, u):
        """Resolve the receiver and element at each generic read site."""
        for i, kind in enumerate(u.kinds):
            if kind != 'Index' or i in u.t.synthetic:
                continue
            ty = self.calls.infer(u, u.role(i, 'expr')).body()
            if ty.kind != 'sized':
                continue
            proc = u.container.get(u.ancestor(i, {'Procedure'}))
            element = self.calls.infer(u, i)
            require(proc is not None and element == ty.args[1], 'unresolved generic read')
            self.reads.setdefault(proc, []).append((ty, u, i))
            yield proc, ty

    def specialize_arrays(self, call, unit, site):
        """Use one dispatch environment for all type sites and body reads.
        A parameter may have several uses or none. Neither changes how
        many array types were declared.
        """
        if not self.lengths and not self.reads:
            return (), ()
        signature, _ = call.selected()
        lengths = self.lengths.get(signature.key, ())
        reads = self.reads.get(signature.key, ())
        if not lengths and not reads:
            return (), ()
        index = next(i for i, candidate in enumerate(call.candidates) if candidate[0] is signature)
        instance = call.templates[index]
        env = dict(signature.bindings)

        def witness(template, actual):
            self.evidence.add(f'ThorIdentity.equal (ThorDispatch.Instance.env {instance}) emptyEnv '
                              f'{template.lean()} {actual.lean()}')

        def specialize(template):
            actual = template.subst(env)
            require(actual.kind == 'fixed' and closed(actual),
                    f'unresolved array length in {signature.key}')
            self.measure(actual)
            witness(template, actual)
            return actual

        arrays = tuple(specialize(ty) for ty in lengths)
        sites = []
        for template, owner, read in reads:
            length, item = specialize(template).args
            if item.kind != 'atom' or item.args[0] not in ('int', 'bool'):
                raise Outside(f'{unit.location(site)} expected a scalar generic read instance '
                              f'(int or bool) for the read at {owner.location(read)}')
            witness(template.args[1], item)
            sites.append((length, item.args[0]))
        if reads:
            self.checked_reads.add(signature.key)
        return arrays, tuple(sites)

    def indices(self, u):
        # The target tree comes from the emitted reads. Type queries and
        # synthesized helper definitions do not add runtime occurrences.
        for i, kind in enumerate(u.kinds):
            if kind == 'Index' and i not in u.t.synthetic:
                yield tuple(self.calls.infer(u, j) for j in (u.role(i, 'expr'), u.role(i, 'index'), i))

    def sections(self, u, compare_indices):
        for i, kind in enumerate(u.kinds):
            if kind != 'Slice' or i in u.t.synthetic:
                continue
            bounds = []
            types = [self.calls.infer(u, u.role(i, 'expr')), self.calls.infer(u, i)]
            for role in ('low', 'high'):
                if u.ns[i]['roles'][role] == [-1, -1]:
                    bounds.append(None)
                    continue
                j = u.role(i, role)
                bounds.append(index_context(u, j) if compare_indices else expression_tree(u, j))
                types.append(self.calls.infer(u, j))
            yield bounds, types

    def iterations(self, u):
        """Include discarded and unused binders. A reference binds an
        element place, not a pointer-typed value. Its mode must agree too.
        """
        for i, kind in enumerate(u.kinds):
            if kind != 'Range' or i in u.t.synthetic:
                continue
            args = u.ns[i]['lists']['names']
            require(1 <= len(args) <= 2, 'expected a value and optional index')
            for ordinal, loc in enumerate(args):
                spelling = tuple(t.text for t in u.t.between(*loc))
                yield (ordinal, spelling), self.calls.range_type(u, i, ordinal)

    def constant_text(self, u, sites):
        # The spelling that nominated a helper is insufficient when a
        # parameter or a local shadows a package constant.
        remaining = set(sites)
        for i, n in enumerate(u.ns):
            pos = (n['start'], n['end'])
            if pos not in remaining or n['kind'] != 'Binary' or n['op'] != '*':
                continue
            remaining.remove(pos)
            for side, base in [('left', not sites[pos]), ('right', sites[pos])]:
                j = u.role(i, side)
                actual = self.calls.infer(u, j)
                expected = primitive('string' if base else 'int', self.types.word)
                require(actual == expected, 'incorrect constant repetition operand type')
                self.evidence.add(f'ThorIdentity.equal emptyEnv emptyEnv {actual.lean()} {expected.lean()}')
                for ref in (j, *u.t.descendant_indices(j)):
                    if ref not in u.references:
                        continue
                    key = u.references[ref].resolve()
                    unit, node, _ = self.calls.value(key)
                    require(
                        unit.kinds[node] == 'PolyType'
                        or unit.kinds[node] == 'Declaration'
                        and not unit.ns[node]['mutable'],
                        'repetition operand is not a constant',
                    )
        require(not remaining, 'unmatched constant repetition site')

    def scalar_uses(self, u, guarded):
        """No other specialization may reach the arithmetic or forwarding body.

        Use resolved identities, including uses in other files. An escape
        through unmodeled callback storage requires another proof.
        """
        integer = primitive('int', self.types.word)
        for i, ref in u.references.items():
            ident = ref.resolve()
            if ident not in guarded:
                continue
            p = u.ns[i]['parent']
            if u.kinds[p] == 'Call':
                dispatch = self.calls.dispatch(u, p)
                choice, _ = dispatch.selected()
                if u.role(p, 'callee') == i:
                    require(
                        choice.key == ident and choice.params and choice.params[0].ty == integer,
                        'generic body requires an integer instance',
                    )
                    self.evidence.add(
                        f'ThorIdentity.equal emptyEnv emptyEnv {choice.params[0].ty.lean()} {integer.lean()}'
                    )
                    continue
                (j,) = [j for j, pos in enumerate(u.ns[p]['lists']['args']) if u.child(p, pos) == i]
                actual = dispatch.args[j].ty
            elif (
                u.kinds[p] == 'Declaration'
                and u.role(p, 'type') is not None
                and len(u.ns[p]['lists']['values']) == 1
            ):
                expected = self.types.read(u, u.role(p, 'type')).subst({})
                args = [Argument(None, self.calls.infer(u, i).subst({}))]
                sig = Signature(ident, (Parameter('', expected, None, False),), integer)
                (witness,) = self.calls.specialize_actuals([sig], args, [0])
                actual = args[0].ty
                self.evidence.add(f'ThorDispatch.instances [{args[0].lean()}] [{witness}]')
                self.evidence.add(f'ThorDispatch.accepts {expected.lean()} {actual.lean()}')
            else:
                raise Outside(f'generic procedure {ident} escaped checked sites')
            require(
                guarded[ident] == 'scalar-square'
                and actual.kind == 'header'
                and actual.args[0].startswith('fn/'),
                'unsupported generic callback placement',
            )
            fs = dict(actual.args[2].fields())
            ts = [ty for key in ['params', 'results'] for _, ty in fs[key].fields()]
            require(ts == [integer, integer], 'generic callback needs int -> int')
            self.evidence.add(f'ThorDispatch.scalarCallback {actual.lean()} {self.types.word}')

    def call_sites(self, u):
        for i, k in enumerate(u.kinds):
            if k != 'Call':
                continue
            callee = u.role(i, 'callee')
            if self.types.metadata(u, i):
                continue
            if u.kinds[callee] == 'Directive' and u.is_config(callee):
                self.calls.infer(u, i)
                continue
            if u.kinds[callee] == 'Selector':
                callee = u.role(callee, 'field')
            require(callee in u.references, 'callee needs a separate receiver proof')
            key = u.references[callee].resolve()
            if key in ('core:time::now', 'core:time::since', 'core:time::duration_seconds'):
                # Include the result type even for a discarded clock sample.
                # The call itself, including its order, remains in the ledger.
                for result in self.calls.results(u, i):
                    yield i, result
                continue
            if key.startswith('builtin/') or library(key):
                continue
            if self.types.constructor(key):
                yield i, self.types.read(u, i)
                continue
            scalar = self.calls.conversion(u, i, key)
            if scalar:
                yield i, scalar
                continue
            for instance in self.calls.instances(key):
                yield i, self.calls.dispatch(u, i, instance)


def index_schedule(unit):
    """Potential bound calls and reads in completion order, with guard edges.

    The target is the projection of the checked Odin helpers. In particular
    their type witnesses have already been removed. A nested call completes
    before its parent, and a matrix row is checked before the next bound.
    A right edge describes conditional work, not a claim that it ran.
    """
    events = []
    for i, kind in enumerate(unit.kinds):
        if kind not in ('Call', 'Index', 'Slice') or i in unit.t.synthetic:
            continue
        edges = []
        in_bound = False
        unevaluated = False
        child = i
        while (p := unit.ns[child]['parent']) >= 0:
            k = unit.kinds[p]
            if k == 'Procedure':
                break
            if k == 'Index' and child == unit.role(p, 'index'):
                in_bound = True
            if k == 'Slice' and child != unit.role(p, 'expr'):
                in_bound = True
            if k == 'Binary' and unit.ns[p]['op'] in ('&&', '||'):
                side = 'left' if child == unit.role(p, 'left') else 'right'
                edges.append(unit.ns[p]['op'] + '.' + side)
            if k in ('If', 'For') and child == unit.role(p, 'cond'):
                edges.append(k.lower())
            if k == 'Call':
                callee = unit.role(p, 'callee')
                if callee in unit.references and unit.references[callee].resolve() in (
                        'builtin/type_of', 'builtin/size_of', 'builtin/align_of'):
                    unevaluated = True
                    break
            child = p
        if unevaluated:
            continue
        if kind == 'Index':
            action = '[]'
        elif kind == 'Slice':
            action = '[:]'
        elif in_bound:
            callee = unit.role(i, 'callee')
            require(unit.kinds[callee] == 'Ident', 'expected a direct index call')
            action = unit.ns[callee]['name'] + '()'
        else:
            continue
        events.append((unit.ns[i]['end'], '/'.join([*reversed(edges), action])))
    return [action for _, action in sorted(events, key=lambda event: event[0])]


def expression_tree(unit, index):
    n = unit.ns[index]
    tokens = tuple(w.text for w in unit.t.between(n['start'], n['end']))
    nodes = tuple((unit.kinds[j], unit.ns[j]['op'], len(unit.children[j]))
                  for j in (index, *unit.t.descendant_indices(index)))
    return tokens, nodes


def index_context(unit, i):
    """Compare the surrounding expression when a nested bound was folded.

    Only used alongside compare_bounds, which checks every index, including
    each omitted subtree here. Preserve the base, operand order, calls and
    grouping. A fixed negative fold puts parentheses around the base.
    """
    n = unit.ns[i]
    if n['kind'] == 'Index':
        base = unit.role(i, 'expr')
        if unit.kinds[base] == 'Paren':
            base = unit.role(base, 'expr')
        if unit.kinds[base] == 'Ident':
            return 'Index', unit.ns[base]['name']
    if not unit.children[i]:
        return expression_tree(unit, i)
    return n['kind'], n['op'], tuple(index_context(unit, j) for j in unit.children[i])


def indexed_stores(unit):
    for i, n in enumerate(unit.ns):
        if n['kind'] != 'Assignment' or i in unit.t.synthetic:
            continue
        def terms(side):
            for span in n['lists'][side]:
                j = unit.child(i, span)
                # Bound folds are compared independently. Preserve the root
                # of each place and its position on each side of the store.
                if unit.kinds[j] != 'Index':
                    yield expression_tree(unit, j)
                    continue
                depth = 0
                while unit.kinds[j] == 'Index':
                    depth += 1
                    j = unit.role(j, 'expr')
                while unit.kinds[j] == 'Paren':
                    j = unit.role(j, 'expr')
                yield depth, expression_tree(unit, j)
        if any(unit.kinds[unit.child(i, span)] == 'Index' for span in n['lists']['lhs']):
            yield n['op'], tuple(terms('lhs')), tuple(terms('rhs'))


def compare_bounds(source, u, target, v, proofs):
    """Compare the two parsed bounds, including grouping and associativity.

    The only erased references allowed here are constant uses in a checked
    negative fixed-array fold. Check these separately at the folded site.
    """
    def bounds(unit):
        return [(i, unit.role(i, 'index')) for i, k in enumerate(unit.kinds)
                if k == 'Index' and i not in unit.t.synthetic]

    src, dst = bounds(u), bounds(v)
    match(len(src) == len(dst), 'indexed expression count differs')
    erased = set()
    for (i, a), (_, b) in zip(src, dst):
        before, after = expression_tree(u, a), expression_tree(v, b)
        if before == after:
            continue
        if any(k == 'Index' for k, _, _ in before[1]) and index_context(u, a) == index_context(v, b):
            continue
        reason = f'source byte {u.ns[a]["start"]}, index expression differs'
        base = source.calls.infer(u, u.role(i, 'expr')).body()
        match(base.kind == 'fixed' and v.kinds[b] == 'Literal', reason)
        _, n = Reader.index_term(source, u, a, set())
        match(n is not None and -base.args[0] <= n < 0 and after[0] == (str(base.args[0] + n),), reason)
        # Resolve every erased use against the actual target declarations
        # in the target index's scope. Never erase a runtime reference.
        for k in (a, *u.t.descendant_indices(a)):
            if u.kinds[k] != 'Ident':
                continue
            use = u.use(k)
            counterpart = v.use(b, use.name)
            proofs.append('ThorNames.' + paired([use], [counterpart]))
            values = []
            for side, key in ((source, use.resolve()), (target, counterpart.resolve())):
                unit, owner, expr = side.calls.value(key)
                match(unit.kinds[owner] == 'Declaration' and not unit.ns[owner]['mutable']
                      and expr is not None, reason)
                values.append(Reader.index_term(side, unit, expr, set()))
            match(values[0] == values[1] and values[0][1] is not None, reason)
            erased.add(use.offset)
    return erased


def judgment(before, after, arch, erased=None, sizes=None, guarded=None, repeats=None, families=None):
    source, target = Side(before, arch), Side(after, arch)
    target.calls.erased = erased or ()
    if sizes:
        source.types.constants.update(sizes)
        target.types.constants.update(sizes)
    proofs = []
    external = set()
    checked = {}
    match(before.units.keys() == after.units.keys(), 'unit identities differ')
    sites = {
        k: (u.uses(source.contextual), after.units[k].uses(target.contextual))
        for k, u in before.units.items()
    }
    # A caller may precede the file defining its callee.
    extent_counts = {}
    for key, u in before.units.items():
        if {'symbolic-length', 'computed-length'}.intersection((families or {}).get(key, ())):
            src = list(source.array_lengths(u))
            dst = list(target.array_lengths(after.units[key]))
            match(src and src == dst, f'{key}: array length expression or binding differs')
            extent_counts[key] = len(src)
        if 'instance-read' in (families or {}).get(key, ()):
            src = list(source.array_reads(u))
            dst = list(target.array_reads(after.units[key]))
            match(src and src == dst, f'{key}: generic read receiver or element differs')
    for key, u in before.units.items():
        v = after.units[key]
        left, right = sites[key]
        if repeats and key in repeats:
            source.constant_text(u, repeats[key])
        if guarded:
            source.scalar_uses(u, guarded)
            target.scalar_uses(v, guarded)
        features = (families or {}).get(key, ())
        surviving = left
        if 'read-path' in features:
            folded = compare_bounds(source, u, target, v, proofs)
            surviving = [ref for ref in left if ref.offset not in folded]
        relation = paired(surviving, right)
        if key.endswith('.odin'):
            relation = native_context(before, after, left, right)
        proofs.append('ThorNames.' + relation)
        names = set()
        if 'named-results' in features:
            src, dst = list(source.result_frames(u)), list(target.result_frames(v))
            match(src and len(src) == len(dst), 'named result count differs')
            for a, b in zip(src, dst):
                match(a.subst({}) == b.subst({}), 'named result name, order or type differs')
                for side, layout in ((source, a), (target, b)):
                    for _, ty in layout.fields():
                        side.measure(ty)
                proofs.append('ThorIdentity.equal emptyEnv emptyEnv ' + a.lean() + ' ' + b.lean())
        layouts = {}
        if key in extent_counts:
            layouts['extents'] = extent_counts[key]
        if 'aggregate-literal' in features:
            src, dst = list(source.initializers(u)), list(target.initializers(v))
            match(src and len(src) == len(dst), 'typed initializer count differs')
            layouts['initializers'] = len(src)
            for a, b in zip(src, dst):
                match(a.subst({}) == b.subst({}), 'typed initializer layout differs')
                source.measure(a)
                target.measure(b)
                proofs.append('ThorIdentity.equal emptyEnv emptyEnv ' + a.lean() + ' ' + b.lean())
        if 'read-path' in features:
            src, dst = list(source.indices(u)), list(target.indices(v))
            match(src and len(src) == len(dst), 'indexed expression count differs')
            layouts['indices'] = len(src)
            for lhs, rhs in zip(src, dst):
                for a, b in zip(lhs, rhs):
                    match(a.subst({}) == b.subst({}), 'index receiver, bound or element type differs')
                    proofs.append('ThorIdentity.equal emptyEnv emptyEnv ' + a.lean() + ' ' + b.lean())
        if 'indexed-write' in features:
            stores = list(indexed_stores(u))
            match(stores and stores == list(indexed_stores(v)), 'indexed destinations, operation or values differ')
            layouts['indexed_stores'] = len(stores)
        if 'indexed-slice' in features:
            with_indices = 'read-path' in features
            src = list(source.sections(u, with_indices))
            dst = list(target.sections(v, with_indices))
            match(src and len(src) == len(dst), 'slice count differs')
            layouts['sections'] = len(src)
            for (low_high, lhs), (other, rhs) in zip(src, dst):
                match(low_high == other, 'slice endpoints differ')
                for a, b in zip(lhs, rhs):
                    match(a.subst({}) == b.subst({}), 'slice receiver, bound or result type differs')
                    proofs.append('ThorIdentity.equal emptyEnv emptyEnv ' + a.lean() + ' ' + b.lean())
        if 'index-call' in features and ('read-path' in features or 'indexed-slice' in features):
            schedule = index_schedule(u)
            match(schedule == index_schedule(v), 'indexed evaluation order or guard differs')
            layouts['index_schedule'] = schedule
        if 'iteration' in features:
            src, dst = list(source.iterations(u)), list(target.iterations(v))
            match(src and len(src) == len(dst), 'iteration binder count differs')
            layouts['iteration_binders'] = len(src)
            for (lhs, a), (rhs, b) in zip(src, dst):
                match(lhs == rhs, 'iteration binder, order or reference mode differs')
                match(a.subst({}) == b.subst({}), 'iteration element or index type differs')
                source.measure(a)
                target.measure(b)
                proofs.append('ThorIdentity.equal emptyEnv emptyEnv ' + a.lean() + ' ' + b.lean())
        if 'local-constant' in features:
            for site, ident in u.binder.items():
                node = u.ns[site]['parent']
                if u.scope[node] and u.kinds[node] == 'Declaration' and not u.ns[node]['mutable']:
                    names.add(ident)
        for use in left:
            ident = use.resolve()
            if ident.startswith('builtin/') or library(ident):
                external.add(ident)
                continue
            if ident in before.projections:
                match(after.projections.get(ident) == before.projections[ident], 'changed using receiver')
                source.bind_projection(ident)
                target.bind_projection(ident)
            require(ident in before.definitions or ident in source.fields, 'nonlocal type identity ' + ident)
            names.add(ident)
        calls = list(source.call_sites(u))
        other = list(target.call_sites(v))
        match(len(calls) == len(other), 'call inventory differs')
        for (left_site, a), (right_site, b) in zip(calls, other):
            if isinstance(a, Shape) or isinstance(b, Shape):
                match(
                    isinstance(a, Shape) and isinstance(b, Shape) and a.subst({}) == b.subst({}),
                    'type application changed',
                )
                source.measure(a)
                target.measure(b)
                proofs.append('ThorIdentity.equal emptyEnv emptyEnv ' + a.lean() + ' ' + b.lean())
            else:
                proofs.append('ThorDispatch.' + a.compare(b))
                lhs, left_reads = source.specialize_arrays(a, u, left_site)
                rhs, right_reads = target.specialize_arrays(b, v, right_site)
                match(lhs == rhs, 'specialized array lengths differ')
                if lhs:
                    layouts.setdefault('extent_instances', []).append([t.args[0] for t in lhs])
                match(left_reads == right_reads, 'specialized read instances differ')
                if left_reads:
                    layouts.setdefault('read_instances', []).append([list(x) for x in left_reads])
        typed = 0
        for ident in sorted(names):
            if ident in source.fields:
                require(ident in target.fields, 'missing field witness')
                value = None
            else:
                unit, node, value = source.calls.value(ident)
            if value is not None and unit.kinds[value] == 'ProcedureGroup':
                # Each such reference must be covered at the point of dispatch.
                uses = [i for i, x in u.references.items() if x.resolve() == ident]
                require(
                    uses
                    and all(
                        u.kinds[u.ns[i]['parent']] == 'Call' and u.role(u.ns[i]['parent'], 'callee') == i
                        for i in uses
                    ),
                    'overload set escaped the checked calls',
                )
                continue
            a = source.binding_type(ident)
            b = target.binding_type(ident)
            source.measure(a)
            target.measure(b)
            term = a.lean()
            if ident in (erased or ()):
                require(
                    a.kind == b.kind == 'header'
                    and a.args[0].startswith('fn/')
                    and b.args[0].startswith('proc/'),
                    'expected a checked fn heading',
                )
                # Only the outer permission changes. Retain the convention,
                # nested callback types and result names.
                term = '(ThorIdentity.eraseOuter ' + term + ')'
                a = type(a)('header', ('proc/' + a.args[0][3:], *a.args[1:]))
            match(a.subst({}) == b.subst({}), f'type identity differs for {ident}')
            proofs.append('ThorIdentity.equal emptyEnv emptyEnv ' + term + ' ' + b.lean())
            typed += 1
        checked[key] = dict(references=len(left), typed_bindings=typed, calls=len(calls), **layouts)
    for side in (source, target):
        require(side.reads.keys() == side.checked_reads, 'generic read needs a selected instance')
    proofs.extend(Permissions(source).evidence())
    proofs.extend(sorted(source.evidence | target.evidence))
    return checked, sorted(external), proofs


def replay(compiler, project, lean, script):
    pairs, headings, sizes = {}, {}, {}
    try:
        for key, plan in project.plans.items():
            if inherited(plan):
                pairs[key] = project.pairs[key]
            else:
                pairs[key], headings[key], sizes[key] = projection(project, key)
        left, right = read_pair(compiler, pairs, headings)
        erased = {left.units[k].pkg + '::' + n for k, ns in headings.items() for n in ns}
        arch = Target.host(Path(next(iter(project.pairs)))).arch
        constants = {}
        for k, ns in sizes.items():
            for n, v in ns.items():
                ident = left.units[k].pkg + '::' + n
                require(
                    ident in left.definitions
                    and left.definitions[ident].unit == k
                    and ident in right.definitions
                    and right.definitions[ident].unit == k
                    and ident not in constants,
                    'phase binding needs a unique package identity',
                )
                constants[ident] = v
        guarded = {}
        for key, plan in project.plans.items():
            if key not in headings:
                continue
            procedure = None
            for part in project.evidence[key]['accounting']['target']:
                if part['role'] == 'procedure':
                    procedure = left.units[key].pkg + '::' + plan.target[part['tokens'][0]].text
                elif part['role'] in ('scalar-square', 'scalar-identity', 'forward'):
                    require(
                        procedure in erased and procedure in left.definitions, 'generic declaration identity'
                    )
                    guarded[procedure] = part['role']
                elif part['role'] == 'end':
                    procedure = None
        counts, external, proofs = judgment(
            left,
            right,
            arch,
            erased,
            constants,
            guarded,
            {k: p.repeat_sites for k, p in project.plans.items() if p.repeat_sites},
            {k: p.families for k, p in project.plans.items()},
        )
    except Outside as exc:
        return dict(status='pending', detail=str(exc))
    code = [
        'import ThorNames',
        'import ThorDispatch',
        'set_option maxRecDepth 8192',
        'def emptyEnv : ThorIdentity.Env := fun _ => none',
    ]
    header = '\n'.join(code) + '\n'
    goals = [f'example : {term} = true := by decide +kernel\n' for term in proofs]
    if goals and hasattr(lean, 'check_terms'):
        lean.check_terms(header, goals)
    else:
        script.write_text(header + ''.join(goals), encoding='utf8')
        lean(str(script))
    return dict(
        status='checked',
        projected=sorted(headings),
        files=counts,
        external=external,
        assumptions=[
            'frontend scopes and bindings supplied by the reader',
            'native atom layouts and complete specialization candidates',
        ],
    )
