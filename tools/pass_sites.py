"""Independent source-directed token grammars for the later translation stages.

Every grammar accounts for an entire site, including type-only operands.
Keep generated support declarations in their actual lexical owner. A missing
or additional declaration must change the matched token stream.
"""
import hashlib
import json
import os
from pathlib import Path
import re
from dataclasses import replace

if __package__:
    from .translation_sites import (
        Reader as Base,
        Pair,
        match,
        PREFIX,
        boolean,
        compact,
        require,
        site,
        span,
    )
else:
    from translation_sites import (
        Reader as Base,
        Pair,
        match,
        PREFIX,
        boolean,
        compact,
        require,
        site,
        span,
    )


def contains_support():
    routines = []
    for name, typ in [
        ('array', '[$N]'),
        ('slice', '[]'),
        ('dynamic', '[dynamic]'),
        ('fixed', '[dynamic;$N]'),
    ]:
        routines.append(
            f'{name} :: proc "contextless"(values:$C/{typ}$E,value:E)->bool '
            '{for element in values {if element==value {return true}};return false}'
        )
    routines.extend(
        [
            'map :: proc "contextless"(values:$C/map[$K]$V,value:K)->bool{return value in values}',
            'bits :: proc "contextless"(values:$C/bit_set[$E],value:E)->bool{return value in values}',
            'set :: proc "contextless"(values:__sets.Set($E),value:E)->bool{return value in values.table}',
            'pointer :: proc "contextless"(values:^$C,value:$E)->bool{return __contains(values^,value)}',
        ]
    )
    names = ['__contains_' + r.split()[0] for r in routines]
    functions = ['__contains_' + r for r in routines] + ['__contains :: proc{' + ','.join(names) + '}']
    return ''.join('\n@(private="file")\n' + f for f in functions)


class Expressions(Base):
    def extensions(self):
        self.modules, self.prelude, self.records = set(), {}, {}
        self.sequence_contains = False
        for n in self.ns:
            kind = n['kind']
            if kind == 'StructType':
                decl = self.ns[n['parent']]
                require(decl['kind'] == 'Declaration', 'expected a named record')
                fields = self.at(n['roles']['fields'], 'Fields')
                members = [
                    f
                    for f in self.ns
                    if f['kind'] == 'Field'
                    and fields['start'] <= f['start']
                    and f['end'] <= fields['end']
                ]
                if all(self.text(f['roles']['type']) == 'int' for f in members):
                    self.records[self.text(decl['lists']['names'][0])] = [
                        self.text(b) for f in members for b in f['lists']['names'] if self.text(b) != '_'
                    ]
            if kind == 'Declaration':
                table = self.locals.get(self.proc(n), self.globals)
                for name, b in zip(n['lists']['names'], n['lists']['values']):
                    key, word = self.text(name), self.text(b)
                    if key not in table or table[key].typ:
                        continue
                    if compact(word).startswith('set[int]{') and self.at(b)['kind']=='Compound':
                        table[key] = replace(table[key], typ='set[int]')
                    elif word.split('{')[0] in self.records:
                        table[key] = replace(table[key], typ=word.split('{')[0])
                    elif word.startswith('[') and self.at(b)['kind'] == 'Compound' and word.endswith(']'):
                        elems = self.at(b)['lists']['elems']
                        if elems and all(self.operand_type(n, el) == 'int' for el in elems):
                            table[key] = replace(table[key], typ=f'[{len(elems)}]int')
                    elif (m := re.fullmatch(r'(\w+)\[:\]', word)) and m[1] in table:
                        table[key] = replace(table[key], typ=re.sub(r'^\[\d+\]', '[]', table[m[1]].typ))
        for j, n in enumerate(self.ns):
            kind, op = n['kind'], n['op']
            rule = None
            if kind == 'Compound' and self.text(n['roles']['open']) == '[':
                rule = 'array'
            elif kind == 'Compound' and compact(self.text(span(n))).startswith('set[int]{'):
                rule = 'set_literal'
            elif kind == 'Call' and self.text(n['roles']['callee']) in ('len','delete'):
                args=n['lists']['args']
                if len(args)==1 and self.operand_type(n,args[0])=='set[int]':
                    require(self.text(n['roles']['callee']) not in self.globals, 'shadowed set builtin')
                    rule = 'set_builtin'
            elif kind == 'Ternary' and op in ('?', 'if'):
                rule = 'ternary'
            elif kind == 'Call' and self.text(n['roles']['callee']) in ('min', 'max'):
                args = n['lists']['args']
                if len(args) == 1 and ('ellipsis' in n['roles'] or self.text(args[0]).startswith('**')):
                    rule = 'extreme'
            elif kind == 'Range' and 'value_type' in n['roles']:
                rule = 'typed_range'
            elif kind == 'Range' and 'index_type' in n['roles']:
                rule = 'typed_index'
            elif kind == 'Binary':
                if op in ('**', '++'):
                    rule = 'power' if op == '**' else 'concat'
                elif op == '*' and any(
                    self.text(n['roles'][k]).startswith('"') for k in ('left', 'right')
                ):
                    rule = 'repeat'
                elif op in ('+', '-') and self.records and self.text(n['roles']['left']).isidentifier():
                    if self.operand_type(n, n['roles']['left']) in self.records:
                        rule = 'record_math'
            if rule:
                self.rules[span(n)] = (rule, j)

    def certificate(self, n, model, rule, src, dst, query):
        if not query:
            self.certify(Pair(n['start'], rule, src, dst, model))

    def arguments(self, n, rule, op, spans, query):
        ids = str([x[0] for x in spans])
        self.certificate(n, 'ThorExpr', rule, f'.args ({op}) {ids}', f'.call {ids} ({op})', query)

    def support(self, n, name, body):
        proc = self.proc(n)
        require(proc, 'expected a procedure for private declarations')
        self.prelude.setdefault(proc, {})[name] = body

    def finish(self, program):
        for n in self.ns:
            if n['kind'] != 'Procedure' or self.proc(n) not in self.prelude:
                continue
            declarations = self.prelude[self.proc(n)]
            header = self.raw[self.ns[n['parent']]['start'] : n['roles']['body'][0] + 1]
            require(program.count(header) == 1, 'cannot identify helper owner')
            body = '\n'.join(declarations[key] for key in sorted(declarations))
            program = program.replace(header, header + '\n' + body + '\n', 1)
        if self.sequence_contains:
            program += contains_support()
        return program

    def err(self, offset):
        return self.pattern.var(fr'"__expression_error_{offset}_\d+_end"', 'diagnostic location')

    def loc(self, n, at):
        line, col = self.location(at)
        return '{' + json.dumps(str(self.path)) + f',{line},{col},"{self.proc(n)}"' + '}'

    def array(self, n, env, query):
        es = n['lists']['elems']
        require(es and n['roles']['type'][0] < 0, 'expected nonempty inferred array')
        for item in es:
            self.integer(n, item)
        self.default = True
        self.arguments(n, 'expr-array', '.array', es, query)
        first = es[0]
        parent = self.ns[n['parent']]
        if parent['kind'] == 'Binary' and parent['op'] == '++':
            left = self.at(parent['roles']['left'])
            if left['kind'] == 'Compound':
                first = left['lists']['elems'][0]
        first = self.render(first, env, True)
        parts = ','.join(self.render(x, env, query) for x in es)
        return f'([{len(es)}]type_of(__default_value({first})){{{parts}}})'

    def set_literal(self, n, env, query):
        es = n['lists']['elems']
        require(es and all(self.operand_type(n, x) == 'int' for x in es), 'expected nonempty int set')
        self.modules.add('sets')
        ids = str([x[0] for x in es])
        self.certificate(n, 'ThorSets', 'collection-set', '.literal ' + ids, '.fromValues ' + ids, query)
        witness = 'type_of(__sets.element_witness((__sets.Set(int)){}))'
        parts = ','.join(self.render(x, env, query) for x in es)
        return f'__sets.from_values({witness},[{len(es)}]{witness}{{{parts}}})'

    def set_builtin(self, n, env, query):
        arg = n['lists']['args'][0]
        delete = self.text(n['roles']['callee']) == 'delete'
        src, dst, method = ('delete', 'destroy', 'destroy') if delete else ('count', 'size', 'count')
        self.certificate(n, 'ThorSets', 'collection-set', f'.{src} {arg[0]}', f'.{dst} {arg[0]}', query)
        self.modules.add('sets')
        return f'__sets.{method}({self.render(arg, env, query)})'

    def membership(self, n, env, query):
        l, r = self.child(n, 'left'), self.child(n, 'right')
        self.integer(n, l)
        self.modules.add('sets')
        neg = n['op'] == 'not_in'
        if self.operand_type(n,r)=='set[int]':
            args = f'{l[0]} {r[0]} {boolean(neg)}'
            self.certificate(n,'ThorSets','collection-set','.member '+args,'.contains '+args,query)
            v, table = self.render(l,env,query),self.render(r,env,query)
            return ('!' if neg else '') + f'(__sets.contains(value={v}, set={table}))'
        self.sequence_contains = True
        self.arguments(n, 'expr-membership', '.member ' + boolean(neg), [l, r], query)
        test = f'__contains(value=({self.render(l,env,query)}),values=({self.render(r,env,query)}))'
        return f'(!{test})' if neg else test

    def extreme(self, n, env, query):
        key = self.text(n['roles']['callee'])
        a = n['lists']['args'][0]
        operand = a if 'ellipsis' in n['roles'] else self.at(a)['roles']['expr']
        kind = 'array' if self.text(a).startswith('**') else 'slice'
        ty = self.operand_type(n, operand)
        require(ty == '[]int' if kind == 'slice' else re.fullmatch(r'\[[1-9]\d*\]int', ty),
                'expected an integer slice or nonempty fixed-array spread')
        self.sequence = True
        op = f".extreme {boolean(key == 'max')} {boolean(kind == 'slice')}"
        self.arguments(n, 'expr-extrema', op, [operand], query)
        return f'__sequence.{key}_{kind}({self.render(operand,env,query)})'

    def power(self, n, env, query):
        a, b = self.child(n, 'left'), self.child(n, 'right')
        for x in (a, b):
            self.integer(n, x)
        self.modules.add('numeric')
        self.default = True
        self.arguments(n, 'expr-power', '.pow', [a, b], query)
        ty = f'type_of(__default_value(true ? ({self.render(a,env,True)}) : ({self.render(b,env,True)})))'
        return f'__numeric.power(({ty})({self.render(a,env,query)}),({ty})({self.render(b,env,query)}))'

    def ternary(self, n, env, query):
        args = [self.child(n, k) for k in ('cond', 'x', 'y')]
        ids = ' '.join(map(site, args))
        self.certificate(n, 'ThorExpr', 'expr-ternary', '.ternary ' + ids, '.branch ' + ids, query)
        g, x, y = (self.render(a, env, query) for a in args)
        return f'(({g}) ? ({x}) : ({y}))'

    def concat(self, n, env, query):
        a, b = self.child(n, 'left'), self.child(n, 'right')
        self.meta = True
        self.arguments(n, 'expr-concat', '.concat', [a, b], query)
        return f'__meta.concatenate({self.render(a,env,query)},{self.render(b,env,query)})'

    def record_math(self, n, env, query):
        a, b = self.child(n, 'left'), self.child(n, 'right')
        typ = self.operand_type(n, a)
        require(typ == self.operand_type(n, b), 'mixed record types')
        fields = self.records[typ]
        require(fields, 'expected integer fields')
        self.arguments(n, 'expr-struct', '.record ' + boolean(n['op'] == '-'), [a, b], query)
        body = ','.join(f'{key}=(((a).{key}) {n["op"]} ((b).{key}))' for key in fields)
        name = self.name('struct_math', n, query)
        self.support(
            n,
            '1' + name,
            name + ' :: #force_inline proc "contextless"(a:$T,b:$U)->T {\n'
            'when T!=U {#panic('
            + self.err(n['start'])
            + ')} else {\nreturn type_of(a){'
            + body
            + '}\n}\n}',
        )
        return f'{name}({self.render(a,env,query)},{self.render(b,env,query)})'

    def typed_range(self, n, env, query):
        typ = self.text(n['roles']['value_type'])
        v = self.text(n['lists']['names'][0])
        expr = self.at(n['roles']['expr'])
        require(
            expr['op'] == '..<' and re.fullmatch(r'[iu](8|16|32|64|128)', typ),
            'expected typed integer range',
        )
        width = int(typ[1:]) - (typ[0] == 'i')
        a, b = (self.text(expr['roles'][k]) for k in ('left', 'right'))
        require(
            all(x.isdigit() and int(x) < 2**width for x in (a, b)), 'expected fitting natural bounds'
        )
        self.certificate(
            n,
            'ThorExpr',
            'loop-typed',
            f'.range {width} {int(a)} {int(b)}',
            f'.loop {int(a)} {int(b)} {width}',
            query,
        )
        name = '__loop_bound_' + site(span(n))
        self.support(n, '0' + name, name + ' :: proc "contextless"($T:typeid,value:T)->T {return value}')
        self.meta = True
        cond = f'(__meta.type_is_integer({typ}) || __meta.type_is_float({typ}))'
        body = self.render(n['roles']['body'], env, query)
        return (
            '{\n#assert('
            + cond
            + ','
            + self.err(n['roles']['value_type'][0])
            + ')\nwhen '
            + cond
            + ' {\n'
            + f'for {v} in {name}({typ},{a})..<{name}({typ},{b}) '
            + body
            + '\n}\n}'
        )

    def typed_index(self, n, env, query):
        index = self.child(n, 'index_type')
        typ = self.text(index)
        require(re.fullmatch(r'[ui](8|16|32|64|128)', typ), 'expected fixed width loop index')
        width = int(typ[1:]) - (typ[0] == 'i')
        v, j = map(self.text, n['lists']['names'])
        b = self.child(n, 'expr')
        self.sequence = self.default = self.meta = True
        self.certificate(
            n,
            'ThorExpr',
            'loop-typed',
            f'.visit {width} {index[0]}',
            f'.checked {index[0]} {width}',
            query,
        )
        actual = self.render(b, env, query)
        t = f'type_of(__default_value({self.render(b,env,True)}))'

        def allowed(x):
            return f'((__meta.type_is_array({x}) && !__meta.type_is_enumerated_array({x})) || __meta.type_is_slice({x}) || __meta.type_is_dynamic_array({x}) || __meta.type_is_fixed_capacity_dynamic_array({x}))'

        predicate = f'({allowed("__meta.type_elem_type("+t+")")} when __meta.type_is_pointer({t}) else {allowed(t)})'
        counter = '__loop_index_' + site(span(n))
        body = self.render(self.child(n, 'body'), env, query)
        return (
            '{\n'
            + f'__sequence.validate_loop_index({t},{typ})\nwhen {predicate} && __meta.type_is_integer({typ}) {{\n'
            f'for {v},{counter} in {actual} {{\n{j} := __sequence.checked_loop_index({counter},{typ},{self.loc(n,index[0])})\n'
            + body
            + '\n}\n}\n}'
        )

    def repeat(self, n, env, query):
        a, b = self.child(n, 'left'), self.child(n, 'right')
        if self.text(b).startswith('"'):
            a, b = b, a
        require(self.text(b).isdigit() and len(self.text(b)) <= 8, 'expected a literal repetition count')
        count = int(self.text(b))
        self.arguments(n, 'expr-repeat', f'.repeatBytes {count}', [a], query)
        self.default = self.meta = True
        name = self.name('repeat', n, query)
        base, num, wide = [name + '_' + k for k in ('base', 'count', 'wide')]
        empty = f'(({base})[:0] when type_of(__default_value({base}))==string else type_of(__default_value({base}))(""))'
        lines = [f'{base} :: ({self.text(a)})+""', f'{num} :: ({count})']
        for k, (condition, pos) in enumerate(
            [
                (f'__meta.type_is_integer(type_of(__default_value({num})))', n['start']),
                (f'{num}>=0', b[0]),
                (f'len({base})==0 || {wide}<=u128(16777216)/u128(max(len({base}),1))', n['start']),
            ]
        ):
            if k == 2:
                lines.append(f'{wide} :: u128({num})')
            lines.extend([f'#assert({condition},{self.err(pos)})', f'when {condition} {{'])
        chunk, prev = base, empty
        for bit in range(max(1, count.bit_length())):
            x, y = f'{name}_chunk_{bit}', f'{name}_result_{bit}'
            rhs = base if not bit else f'({chunk}+{chunk}) when ({wide}>>{bit})!=0 else {empty}'
            lines.extend(
                [f'{x} :: {rhs}', f'{y} :: ({prev}+{x}) when ({wide}&(u128(1)<<{bit}))!=0 else {prev}']
            )
            chunk, prev = x, y
        lines.append(f'{name} :: {prev}')
        lines.extend(['} else {\n' + name + ' :: ' + empty + '\n}'] * 3)
        self.support(n, '2' + name, '\n'.join(lines))
        return name


# Only the compiler's closed compile-time type-checking library is pinned.
# No user body, call, type argument, cleanup or result may enter this digest.
PURE_LIBRARY = '2fb4d54d8179eb3a013a96d1ec9c545d78c9bc47a466fc81309f24aacd58bcd1'
VALIDATE = '__pure_validate_4f53cda18c2baa0c'


def validator_digest(library):
    """Pin every byte, including qualification, for all reviewed SDK variants."""
    # Keep one canonical spelling for the reviewed templates. Require the
    # forward transformation too, so an unqualified or doubly qualified
    # type in generated code cannot acquire the canonical digest.
    types = r'(?<=:)(?:bool|string|int)\b|(?<==)(?:rawptr|any)\b'
    canonical = re.sub(r'([:=])__builtin\.(bool|string|int|rawptr|any)\b', r'\1\2', library)
    rebuilt = re.sub(types, lambda m: '__builtin.' + m.group(), canonical)
    match(rebuilt == library, 'incorrect builtin qualification in type validator')
    return hashlib.sha256(canonical.encode()).hexdigest()


def checked_validator_digest(library, *, generic=False):
    """Check the new arm and its unique position before checking the pinned remainder."""
    # Reconstruct the exact emitted spelling, including the recursive mode
    # and its placement between the reference-input and dynamic-array arms.
    # This preserves all reviewed target-specific helper bytes.
    name = '__pure_validate' if generic else VALIDATE
    fixed = ('else when Result && __meta.type_is_fixed_capacity_dynamic_array(T){'
             + name + '_mode(__meta.type_elem_type(T),true,false,false,Depth+1,Site,4)} ')
    marker = 'else when __meta.type_is_dynamic_array(T){'
    match(library.count(marker) == 1 and library.count(fixed) == 1
          and fixed + marker in library, 'incorrect fixed-capacity type validator')
    return validator_digest(library.replace(fixed + marker, marker, 1))


class Control(Expressions):
    def metadata(self, f):
        self.pure = {n['start'] for n in f['nodes'] if n['kind'] == 'Procedure' and n.get('pure')}
        keywords = {
            n['start']
            for n in f['nodes']
            if n['kind'] == 'ProcedureType' and self.raw[n['start'] : n['start'] + 2] == 'fn'
        }
        require(
            sorted(f['edits'], key=lambda x: x['start'])
            == [dict(start=x, end=x + 2, text='proc') for x in sorted(keywords)],
            'unsupported source edits',
        )

    def prepare(self, odin):
        if not self.pure:
            return odin
        prefixes = set(PREFIX.findall(odin))
        match(len(prefixes) == 1, 'expected a single private fn namespace')
        prefix = next(iter(prefixes))
        lib = odin.find('@(private="file")\n' + prefix + VALIDATE[2:] + '_mode::')
        last = odin.find('\n' + prefix + VALIDATE[2:] + '::proc ', lib)
        end = odin.find('\n', last + 1)
        match(0 <= lib < last < end, 'missing fn type library')
        library = odin[lib:end].strip().replace(prefix, '__')
        match(checked_validator_digest(library) == PURE_LIBRARY, 'unreviewed fn type library')
        return (odin[:lib] + odin[end:]).replace(
            '" [' + prefix + 'pure_type_site_', '" [__pure_type_site_'
        )

    def extensions(self):
        super().extensions()
        for j, n in enumerate(self.ns):
            kind = n['kind']
            if kind == 'Field' and self.proc(n):
                fields = self.ns[n['parent']]
                parent = self.ns[fields['parent']]
                if (
                    parent['kind'] == 'ProcedureType'
                    and '->' in self.raw[parent['start'] : fields['start']]
                ):
                    local = self.locals.get(self.proc(n), {})
                    for b in n['lists']['names']:
                        key = self.text(b)
                        if key in local and b[0] != n['roles']['type'][0]:
                            local[key] = replace(local[key], indirect=True)
            if kind == 'SwitchExpr' and span(n) not in self.rules:
                parent = self.ns[n['parent']]
                if parent['kind'] == 'Assignment':
                    self.rules[span(parent)] = ('switch_store', n['parent'])
                else:
                    self.rules[span(n)] = ('switch_value', j)
            elif kind == 'OrElse' and self.at(n['roles']['y'])['kind'] == 'FallbackList':
                self.rules[span(n)] = ('fallback', j)
            elif kind == 'OrReturn':
                self.rules[span(n)] = ('or_return', j)
            elif kind == 'OrPanic':
                self.rules[span(n)] = ('panic', j)
            elif kind == 'Comprehension':
                self.rules[span(n)] = ('collect', j)
            elif kind == 'Procedure' and n.get('pure'):
                self.pure_proc(j, n)
            elif kind == 'Defer':
                self.rules[span(n)] = ('defer', j)

    def pure_proc(self, j, n):
        require(self.text(span(n)).startswith('fn('), 'expected fn keyword')
        header = self.text(n['roles']['type'])
        sig = re.fullmatch(r'fn\((\w+):int\)->int', compact(header))
        require(sig, 'expected single integer input/result')
        self.modules.add('pure')
        self.meta = True
        ids = [
            k
            for k, t in enumerate(self.ns)
            if t['kind'] == 'Ident'
            and t['name'] == 'int'
            and n['start'] <= t['start'] < n['roles']['body'][0]
        ]
        require(len(ids) == 2, 'unexpected fn signature')
        self.rules[n['start'], n['start'] + 2] = ('keyword', j)
        header = self.headers[self.proc(n)]
        header[header.index('fn')] = 'proc'
        self.checks = getattr(self, 'checks', {})
        self.checks[
            self.proc(n)
        ] = f'{VALIDATE}(type_of({sig[1]}),false,true,false,0," [__pure_type_site_{j}_{ids[0]}]")\n{VALIDATE}(int,true,true,false,0," [__pure_type_site_{j}_{ids[1]}]")'
        if any(t['kind'] == 'SwitchExpr' and self.proc(t) == self.proc(n) for t in self.ns):
            s = '__pure_scratch_' + str(n['start'])
            self.checks[
                self.proc(n)
            ] += f"""
{s}:__pure.Scratch
__pure.scratch_init(&{s})
defer __pure.scratch_destroy(&{s})
context.allocator=__pure.scratch_allocator(&{s})
context.temp_allocator=context.allocator"""
        for k, t in enumerate(self.ns):
            if (
                t['kind'] == 'Return'
                and self.proc(t) == self.proc(n)
                and not self.text(span(t)).startswith('return ')
            ):
                # Insert before (rather than over) another operation at the same span.
                self.rules[t['start'], t['start']] = ('implicit', k)

    def finish(self, program):
        for n in self.ns:
            if n['kind'] == 'Procedure' and self.proc(n) in getattr(self, 'checks', {}):
                head = self.raw[n['start'] + 2 : n['roles']['body'][0] + 1]
                decl = self.ns[n['parent']]
                key = self.raw[decl['start'] : n['start']] + 'proc' + head
                require(program.count(key) == 1, 'ambiguous fn header')
                program = program.replace(key, key + '\n' + self.checks[self.proc(n)] + '\n', 1)
        return super().finish(program)

    def keyword(self, n, env, query):
        # A syntactic erasure has no separate dynamic site.
        return 'proc'

    def implicit(self, n, env, query):
        x = site(span(n))
        self.certificate(n, 'ThorControl', 'fn-tail', '.tail ' + x, '.ret ' + x, query)
        return 'return '

    def defer(self, n, env, query):
        b = self.child(n, 'stmt')
        self.certificate(
            n,
            'ThorControl',
            'eval-defer',
            f'.deferred {n["end"]} [{b[0]}]',
            f'.run [{b[0]}] {n["end"]}',
            query,
        )
        return 'defer ' + self.render(b, env, query)

    def fallback(self, n, env, query):
        x = self.child(n, 'x')
        args = self.at(n['roles']['y'])['lists']['args']
        require(len(args) > 1 and all(self.text(a) != '_' for a in args), 'expected kept defaults')
        call = self.render(x, env, query)
        name = '__fallback_shape_' + str(
            next(i for i in self.names[self.child(n, 'y')] if self.ns[i]['kind'] == 'FallbackList')
        )
        fields = ','.join(f'v{k}:T{k}' for k in range(len(args)))
        params = ','.join(f'_: $T{k}' for k in range(len(args)))
        self.support(
            n,
            '4' + name,
            name + '::proc "contextless"(' + params + ',_:$Status)->struct{' + fields + '}{return {}}',
        )
        defaults = ''.join(f'v{k}={self.render(b,env,query)},' for k, b in enumerate(args))
        data = f'{x[0]} (some {[b[0] for b in args]})'
        self.certificate(n, 'ThorControl', 'optional-list', '.attempt ' + data, '.guard ' + data, query)
        return (
            call
            + ' or_else expand_values(type_of('
            + name
            + '('
            + self.render(x, env, True)
            + ')){'
            + defaults
            + '})'
        )

    def or_return(self, n, env, query):
        operand = self.child(n, 'expr')
        self.certificate(n, 'ThorControl', 'optional-return', f'.propagate {operand[0]}',
                         f'.forwarded {operand[0]}', query)
        return self.render(operand, env, query) + ' or_return'

    def panic(self, n, env, query):
        x = self.child(n, 'expr')
        inner, params, args = self.frame(n, env)
        call = self.render(x, inner, query)
        original = self.text(x)
        require(re.fullmatch(r'\w+\([^()]*\)', original), 'expected a direct optional call')
        name = self.name('or_panic', n, query)
        self.modules.add('optional')
        stamp = '__optional_' + site(span(n))
        value, status = stamp + '_value_0', stamp + '_status'
        label = json.dumps(
            'unexpected failure\n  expression: ' + original + '\n  procedure: ' + self.proc(n)
        )
        body = f'{value},{status}:={call}\nif !__optional.succeeded({status}) {{ __optional.failure({status},{label},{self.loc(n,x[0])},false) }}\nreturn {value}'
        params.append('$__Result:typeid')
        args.append(
            'type_of('
            + self.render(x, env, True)
            + ' or_else __optional.failure_contextless(false,"",{}))'
        )
        self.support(
            n, '5' + name, name + '::proc "odin"(' + ','.join(params) + ')->__Result {\n' + body + '\n}'
        )
        data = site(x) + ' none'
        self.certificate(n, 'ThorControl', 'optional-panic', '.attempt ' + data, '.guard ' + data, query)
        return name + '(' + ','.join(args) + ')'

    def collect(self, n, env, query):
        raw = self.text(span(n))
        m = re.fullmatch(r'\[([^\[\]]+?)\s+for\s+(\w+)\s+in\s+(\w+)\s+if\s+([^\[\]]+)\]', raw)
        require(m, 'expected filtered sequence comprehension')
        out, v, src, guard = m.groups()
        inner, params, args = self.frame(n, env)
        require(
            v not in inner and v not in self.globals and src in inner, 'ambiguous comprehension bindings'
        )
        b = lambda k: (n['start'] + m.start(k), n['start'] + m.end(k))
        self.at(b(1))
        self.at(b(4))
        xs = self.render(b(3), inner, query)
        item = self.render(b(1), inner, query)
        keep = self.render(b(4), inner, query)
        first = f'__default_value((type_of(__comprehension.first({src}))){{}})'
        witness = self.render(b(1), {**env, v: (first, first)}, True)
        name = self.name('comprehension', n, query)
        result = '__comprehension_' + site(span(n))
        self.modules.add('comprehension')
        self.default = self.meta = True
        args.append('[]type_of(__default_value(' + witness + '))')
        params.append('$__Result:typeid')
        code = (
            name
            + '::proc "odin"('
            + ','.join(params)
            + ')->__Result {\n'
            + result
            + ': [dynamic]__meta.type_elem_type(__Result)\n'
            + f'for {v} in {xs} {{\nif {keep} {{\n__comprehension.append_one(&{result},{item},{self.loc(n,b(1)[0])})\n}}\n}}\n'
            + f'return __Result(__comprehension.finish_slice(&{result},{self.loc(n,n["start"])}))\n}}'
        )
        self.support(n, '3' + name, code)
        data = ' '.join(site(b(k)) for k in (3, 4, 1))
        self.certificate(
            n, 'ThorControl', 'collection-build', '.collect ' + data, '.append ' + data, query
        )
        return name + '(' + ','.join(args) + ')'

    def switch_value(self, n, env, query):
        return self.plain_switch(n, n, None, env, query)

    def switch_store(self, n, env, query):
        require(
            n['op'] == '=' and len(n['lists']['lhs']) == len(n['lists']['rhs']) == 1,
            'expected a single store',
        )
        lhs = n['lists']['lhs'][0]
        require(self.text(lhs).isidentifier(), 'expected a simple switch destination')
        return self.plain_switch(n, self.at(n['lists']['rhs'][0]), lhs, env, query)

    def plain_switch(self, n, sw, lhs, env, query):
        inner, params, args = self.frame(n, env)
        tag = self.child(sw, 'selector')
        self.integer(n, tag)
        arms, tests, choices, lines = [], [], [], []
        default = 0
        if lhs:
            lines.append('__switch_lhs_0 := &(' + self.render(lhs, inner, query) + ')')
        lines.append('switch ' + self.render(tag, inner, query) + ' {')
        for pos, patterns, stmts in self.arms(sw):
            if not patterns:
                default = pos
            for pat in patterns:
                self.integer(n, pat)
                tests.append(f'(.eq,{pat[0]},{pos})')
            val = stmts[0]
            skip = self.at(val)['kind'] == 'SwitchBreak'
            require(lhs or not skip, 'break in value arm')
            arms.append(f'({pos},' + ('none' if skip else 'some ' + site(val)) + ')')
            part = 'case ' + ','.join(self.render(b, inner, query) for b in patterns) + ':'
            if not skip:
                self.integer(n, val)
                part += ('__switch_lhs_0^ = ' if lhs else 'return ') + self.render(val, inner, query)
                choices.append(val)
            lines.append(part)
        require(default and choices, 'expected default and value')
        lines.append('}')
        dst = '(some ' + site(lhs) + ')' if lhs else 'none'
        data = f'{dst} {tag[0]} [' + ','.join(tests) + f'] {default} [' + ','.join(arms) + ']'
        self.certificate(
            n,
            'ThorControl',
            'switch-skip' if lhs else 'switch-result',
            '.selectArm ' + data,
            '.dispatch ' + data,
            query,
        )
        if lhs:
            name = self.name('switch_assignment_', n, query)
            self.support(
                n,
                '6' + name,
                name + '::proc "odin"(' + ','.join(params) + ') {\n' + '\n'.join(lines) + '\n}',
            )
            return name + '(' + ','.join(args) + ')'
        self.default = True
        witness = self.render(choices.pop(), env, True)
        for operand in reversed(choices):
            witness = f'(false ? ({self.render(operand,env,True)}) : ({witness}))'
        args.append('type_of(__default_value(' + witness + '))')
        params.append('$__Result_0:typeid')
        return self.helper(
            n, self.name('switch', n, query), params, args, '(__Result_0)', '\n'.join(lines)
        )


class Storage(Control):
    def metadata(self, f):
        self.owners = {start: (a, b) for start, a, b in f['scoped']}
        for a, b in self.owners.values():
            require(self.raw[a:b] == '~', 'unexpected owner annotation')
        edits = [e for e in f['edits'] if (e['start'], e['end']) not in self.owners.values() or e['text']]
        require(len(edits) + len(self.owners) == len(f['edits']), 'missing owner marker')
        super().metadata(dict(f, edits=edits))

    def extensions(self):
        super().extensions()
        found = set()
        for j, n in enumerate(self.ns):
            if n['kind'] == 'Declaration' and n['start'] in self.owners:
                self.rules[span(n)] = ('owned', j)
                found.add(n['start'])
            if n['kind'] == 'ExpressionStatement' and 'f"' in self.text(span(n)):
                self.rules[span(n)] = ('temporary', j)
        require(found == self.owners.keys(), 'orphaned scoped marker')

    def owned(self, n, env, query):
        names, values = n['lists']['names'], n['lists']['values']
        require(len(names) == len(values) == 1 and self.proc(n), 'expected single lexical binding')
        x = self.text(names[0])
        require(compact(self.raw[names[0][1] : values[0][0]]) == '~:=', 'expected mutable owner')
        init = self.render(values[0], env, query)
        alloc = '__scope_allocator_' + str(
            next(k for k in self.names[tuple(names[0])] if self.ns[k]['kind'] == 'Ident')
        )
        self.modules.add('scoped')
        a, b = n['start'], values[0][0]
        self.certificate(
            n, 'ThorStorage', 'scope-owner', f'.owner {a} {b}', f'.register {b} {a} {a}', query
        )
        return (
            f'{alloc}_value:=context.allocator; {alloc}:=&{alloc}_value; {x}:={init}; '
            f'defer {{__scoped.cleanup(&{x},{alloc}^)}}'
        )

    def pure_proc(self, j, n):
        m = re.fullmatch(
            r'fn\((\w+):\[\]int\)->\[\]int\{returnpure\.clone\(\1\);?\}', compact(self.text(span(n)))
        )
        if not m:
            return super().pure_proc(j, n)
        require(
            any(
                t['kind'] == 'Return'
                and self.proc(t) == self.proc(n)
                and re.fullmatch(
                    r'return\s+pure\.clone\(\s*' + re.escape(m[1]) + r'\s*\)', self.text(span(t))
                )
                for t in self.ns
            ),
            'expected an explicit clone return',
        )
        require(
            any(
                t['kind'] == 'Import' and compact(self.text(span(t))) == 'import"thor:pure"'
                for t in self.ns
            )
            and 'pure' not in self.locals[self.proc(n)]
            and 'pure' not in self.globals,
            'expected pure package',
        )
        self.rules[span(n)] = ('promote', j)

    def promote(self, n, env, query):
        j = next(k for k in self.names[span(n)] if self.ns[k]['kind'] == 'Procedure')
        sig = self.text(n['roles']['type'])
        x = compact(sig)[3:].split(':')[0]
        a, b = [
            k
            for k, t in enumerate(self.ns)
            if t['kind'] == 'ArrayType' and n['start'] < t['start'] < n['roles']['body'][0]
        ]
        self.modules.add('pure')
        self.meta = True
        self.certificate(n, 'ThorStorage', 'fn-result', f'.clone {a} {b}', f'.scratch {a} {b}', query)
        p = '__pure_' + str(n['start'])
        s = '__pure_scratch_' + str(n['start'])
        slot = p + '_slot_0'
        r = p + '_result_0'
        return f'''proc{sig[2:]} {{
{p}_allocator:=context.allocator
{VALIDATE}(type_of({x}),false,true,false,0," [__pure_type_site_{j}_{a}]")
{VALIDATE}([]int,true,true,false,0," [__pure_type_site_{j}_{b}]")
{s}:__pure.Scratch
__pure.scratch_init(&{s})
defer __pure.scratch_destroy(&{s})
context.allocator=__pure.scratch_allocator(&{s})
context.temp_allocator=context.allocator
{p}_body::proc({slot}:^${slot}_T,{p}_procedure:string,{p}_allocator:${p}_allocator_T,{x}:[]int)->({r}:[]int){{
defer{{{slot}^=__pure.promote({r},{p}_allocator)}}
{{{r}=pure.clone({x});return transmute(type_of({r})){r}}}
}}
{slot}_value:[]int
{p}_body(&{slot}_value,#procedure,{p}_allocator,{x})
return {slot}_value
}}'''

    def temporary(self, n, env, query):
        call = self.at(span(n), 'Call')
        args = call['lists']['args']
        require(
            self.text(call['roles']['callee']) == 'fmt.println' and len(args) == 1,
            'expected one format argument',
        )
        fmt = self.at(args[0], 'Interpolation')
        m = re.fullmatch(r'f"([a-zA-Z0-9 ]*)\{(\w+)\}([a-zA-Z0-9 ]*)"', self.text(span(fmt)))
        require(m and m[2] in self.locals[self.proc(n)], 'expected one local format capture')
        self.modules.update(('format', 'temporaries'))
        q = '%s_%s' % span(fmt)
        p = '__format_' + q + '_temporary'
        h = '__fstring_expression_%s_%s' % span(n)
        bag = '__fstrings_' + str(n['start'])
        b = '__format_' + str(fmt['start']) + '_builder'
        var = self.pattern.var(r'__owned_value_\d+', 'format capture')
        self.support(
            n,
            '7' + p,
            f'''{p}::proc "odin"(__capture_0:$__Capture_0,__fstring_scope:^__temporaries.Scope)->string{{
{b}:__format.Buffer=---
__format.buffer_init(&{b})
defer __format.buffer_destroy(&{b})
__format.buffer_write_string(&{b},"{m[1]}")
{var}:=(__capture_0)
__format.write_spec(&{b}.builder,{var},grouping=false,width=0,align=.Right,fill=' ',verb='v',precision=-1,plus=false,space=false,zero=false,alternate=false)
__format.buffer_write_string(&{b},"{m[3]}")
return __format.buffer_owned_text(&{b})
}}
{h}::proc "odin"(__capture_0:$__Capture_0){{
{bag}_entries:[1]__temporaries.Entry
{bag}_scope:__temporaries.Scope={{entries={bag}_entries[:]}}
__fstring_scope:=&{bag}_scope
defer __temporaries.destroy(__fstring_scope)
fmt.println(__temporaries.capture(__fstring_scope,{p}((__capture_0),__fstring_scope)))
}}''',
        )
        a, b, c = fmt['start'], fmt['lists']['args'][0][0], n['start']
        self.certificate(
            n,
            'ThorStorage',
            'format-life',
            f'.temporary {a} {b} {c}',
            f'.captureOne {b} {a} {c} {a}',
            query,
        )
        return h + '(' + m[2] + ')'


class Resolution(Storage):
    def metadata(self, f):
        self.qualifiers = {}
        edits = list(f['edits'])
        for name in ('ro', 'mut'):
            for x, a, b in f[name + '_parameters']:
                edit = dict(start=a, end=b, text='')
                require(
                    edit in edits and self.raw[a:b] == '#' + name and self.raw[b:x].isspace(),
                    'invalid slice qualifier',
                )
                edits.remove(edit)
                self.qualifiers[(a, b)] = (x, name)
        self.immutable = set(map(tuple, f['immutables']))
        for a, b in self.immutable:
            markers = [
                e
                for e in edits
                if a < e['start'] < b and e['text'] == '=' and self.raw[e['start'] - 1 : e['end']] == ':>'
            ]
            require(len(markers) == 1, 'expected one immutable marker')
            edits.remove(markers[0])
        self.imports = f['selections']
        super().metadata(dict(f, edits=edits))

    def extensions(self):
        super().extensions()
        self.aliases = {}
        self.groups = {}
        self.defaults = {}
        self.fallbacks = {}
        self.lifted = {}
        self.selected = {}
        self.validations = []
        require(len(self.imports) <= 1, 'expected one selected package')
        for sel in self.imports:
            names = sel['names']
            require(
                not sel['wildcard']
                and not sel['package_name']
                and sel['path'] == '"core:fmt"'
                and compact(self.raw[sel['start'] : sel['end']]) == '/' + ','.join(names),
                'unexpected import selection',
            )
            self.rules[sel['start'], sel['end']] = ('selection', 0)
            for pos, key in zip(sel['positions'], names, strict=True):
                off = pos['offset']
                require(
                    key.isidentifier()
                    and self.raw[off : off + len(key)] == key
                    and key not in self.globals
                    and all(key not in loc for loc in self.locals.values()),
                    'shadowed import',
                )
                self.selected[key] = off
                self.validations.append(
                    f'@(private="file",init)\n__validate_import_{off}::proc "contextless"(){{checked::__import_0.{key}}}'
                )
        for (a, b), (x, _) in self.qualifiers.items():
            j = next((i for i, t in enumerate(self.ns) if t['kind'] == 'Ident' and t['start'] == x), None)
            require(
                j is not None and self.ns[self.ns[j]['parent']]['kind'] == 'Field',
                'missing qualified field',
            )
            self.rules[a, b] = ('permission', j)
        for j, n in enumerate(self.ns):
            kind = n['kind']
            if kind == 'Import' and self.text(n['roles']['path']) == '"thor:intrinsics"':
                self.rules[tuple(n['roles']['path'])] = ('intrinsic_path', j)
            if kind == 'Ident' and self.text(span(n)) in self.selected:
                parent = self.ns[n['parent']]
                require(
                    parent['kind'] == 'Call' and self.child(parent, 'callee') == span(n),
                    'ambiguous import reference',
                )
                self.rules[span(n)] = ('selected_name', j)
            if kind == 'Declaration' and span(n) in self.immutable:
                self.rules[span(n)] = ('freeze', j)
            if kind == 'Declaration' and n['parent'] == 0 and len(n['lists']['values']) == 1:
                name = self.text(n['lists']['names'][0])
                val = self.at(n['lists']['values'][0])
                if val['kind'] == 'Ident':
                    self.aliases[name] = (n['start'], self.text(span(val)))
                if val['kind'] == 'ProcedureGroup':
                    self.groups[name] = [self.text(b) for b in val['lists']['args']]
            if kind == 'Procedure' and self.ns[n['parent']]['kind'] == 'Field':
                field = self.ns[n['parent']]
                fn = self.proc(field)
                sig = self.text(self.ns[self.ns[field['parent']]['parent']]['roles']['params'])
                generic = re.fullmatch(
                    r'(\w+),(\w+):\$(\w+),(\w+):=proc\((\w+),(\w+):\3\)->bool\{return\5[<>]\6;?\}',
                    compact(sig),
                )
                require(generic and fn and fn not in self.fallbacks, 'expected binary generic comparator')
                label = self.pattern.var(r'__default_[0-9a-f]{16}', 'default callback')
                self.fallbacks[fn] = (n, label, generic[3], generic[4])
                self.rules[span(field)] = ('callback_default', n['parent'])
            if (
                kind == 'Field'
                and n['roles']['default'][0] >= 0
                and 'result_type_of' in self.text(span(n))
            ):
                sig = self.ns[self.ns[n['parent']]['parent']]
                s = compact(self.text(span(sig)))
                m = re.fullmatch(
                    r'proc\((\w+):\$(\w+),(\w+):\$\w+,\$(\w+):typeid=(\w+)\.result_type_of\(\3\(\2\{\}\)\)\)->\4',
                    s,
                )
                require(
                    m
                    and any(
                        t['kind'] == 'Import'
                        and compact(self.text(span(t))) == 'import' + m[5] + '"thor:intrinsics"'
                        for t in self.ns
                    ),
                    'expected result type of a unary callback',
                )
                self.defaults[self.proc(n)] = m[4]
                self.rules[span(n)] = ('default_type', j)
        for j, n in enumerate(self.ns):
            if n['kind'] == 'Call':
                callee = self.text(n['roles']['callee'])
                if callee in self.defaults:
                    self.rules[span(n)] = ('specialize', j)
                elif callee in self.fallbacks:
                    self.rules[span(n)] = ('provide', j)
                elif callee in self.groups:
                    self.rules[span(n)] = ('overload', j)

    def pure_proc(self, j, n):
        m = re.fullmatch(
            r'fn\((\w+):int,(\w+):fn\(\w+:int\)->int\)->int\{return\2\(\1\);?\}',
            compact(self.text(span(n))),
        )
        if not m:
            return super().pure_proc(j, n)
        self.rules[span(n)] = ('callback', j)

    def callback(self, n, env, query):
        j = next(k for k in self.names[span(n)] if self.ns[k]['kind'] == 'Procedure')
        sig = self.text(n['roles']['type'])
        a, b = re.fullmatch(r'fn\((\w+):int,(\w+):fn\(\w+:int\)->int\)->int', compact(sig)).groups()
        require(
            re.fullmatch(
                r'\{\s*return\s+' + b + r'\s*\(\s*' + a + r'\s*\)\s*;?\s*\}',
                self.text(n['roles']['body']),
            ),
            'expected direct callback return',
        )
        ids = [
            k
            for k, t in enumerate(self.ns)
            if n['start'] < t['start'] < n['roles']['body'][0]
            and (t['kind'] == 'ProcedureType' or (t['kind'] == 'Ident' and t['name'] == 'int'))
        ]
        require(len(ids) == 5, 'unexpected callback shape')
        self.meta = True
        self.modules.add('pure')
        self.certificate(
            n,
            'ThorResolve',
            'fn-callback',
            f'.callback {ids[0]} {ids[1]}',
            f'.guarded {ids[1]} {ids[0]}',
            query,
        )
        header = re.sub(r'\bfn\b', 'proc', sig)
        return f'''{header}{{
{VALIDATE}(type_of({a}),false,true,false,0," [__pure_type_site_{j}_{ids[0]}]")
{VALIDATE}(type_of({b}),false,true,false,0," [__pure_type_site_{j}_{ids[1]}]")
{VALIDATE}(int,true,true,false,0," [__pure_type_site_{j}_{ids[-1]}]")
return __pure.checked_callback({b})({a}) }}'''

    def intrinsic_path(self, n, env, query):
        package = Path(__file__).resolve().parents[1] / 'runtime/intrinsics'
        root = Path(os.path.commonpath((self.path.parent, package)))
        rel = package.relative_to(root.parent).as_posix()
        self.member(n, n['start'], query)
        return json.dumps('__thor_project:' + rel)

    def member(self, n, k, query):
        x = f'{n["start"]} {k}'
        self.certificate(n, 'ThorResolve', 'names-import', '.imported ' + x, '.qualified ' + x, query)

    def selection(self, n, env, query):
        m = self.imports[0]
        self.member(dict(start=m['start']), m['end'], query)
        return ''

    def selected_name(self, n, env, query):
        key = self.text(span(n))
        self.member(n, self.selected[key], query)
        return '__import_0.' + key

    def finish(self, program):
        for fn, helper in self.lifted.items():
            proc = next(t for t in self.ns if t['kind'] == 'Procedure' and self.proc(t) == fn)
            # Body may contain lowerings. Use the unchanged boundary of
            # the next top-level declaration to place the lifted procedure.
            decl = self.ns[proc['parent']]
            following = [self.ns[i] for i in self.children[0] if self.ns[i]['start'] >= decl['end']]
            require(following and following[0]['kind'] == 'Declaration', 'expected following declaration')
            name = self.text(following[0]['lists']['names'][0])
            hit = list(re.finditer(r'(?m)^' + re.escape(name) + r'\s*::', program))
            require(len(hit) == 1, 'ambiguous callback helper placement')
            pos = hit[0].start()
            program = program[:pos] + helper + '\n' + program[pos:]
        return super().finish(program) + ''.join('\n' + v for v in self.validations)

    def trailing(self):
        return '\nimport __import_0 "core:fmt"' if self.selected else ''

    def permission(self, n, env, query):
        x = n['start']
        name = next(v for pos, v in self.qualifiers.values() if pos == x)
        self.certificate(
            n, 'ThorResolve', 'binding-slice', f'.access {x} {boolean(name=="mut")}', f'.slice {x}', query
        )
        return ''

    def freeze(self, n, env, query):
        require(
            len(n['lists']['names']) == len(n['lists']['values']) == 1,
            'expected single immutable binding',
        )
        rhs = n['lists']['values'][0]
        static = self.text(rhs).startswith('[]') and self.at(rhs)['kind'] == 'Compound'
        data = site(span(n)) + ' ' + boolean(static)
        self.certificate(
            n, 'ThorResolve', 'binding-immutable', '.immutable ' + data, '.local ' + data, query
        )
        return (
            ('@(static,rodata)\n' if static else '')
            + self.text(n['lists']['names'][0])
            + ':='
            + self.render(rhs, env, query)
        )

    def default_type(self, n, env, query):
        a, b = n['start'], n['roles']['default'][0]
        self.certificate(
            n, 'ThorResolve', 'call-type', f'.dependent {a} {b}', f'.explicitType {b} {a}', query
        )
        return '$' + self.defaults[self.proc(n)] + ':typeid'

    def callback_default(self, n, env, query):
        fn = self.proc(n)
        literal, helper, ty, key = self.fallbacks[fn]
        sig = self.text(literal['roles']['type'])
        body = self.text(literal['roles']['body'])
        require(
            re.fullmatch(r'\{\s*return\s+\w+\s*[<>]\s*\w+\s*;?\s*\}', body), 'unsupported default body'
        )
        generic = re.sub(r'(:\s*)' + ty + r'\b', r'\1$' + ty, sig)
        self.meta = True
        self.lifted[fn] = helper + '::' + generic + body
        self.certificate(
            n,
            'ThorResolve',
            'call-default',
            f'.supply {n["start"]} {literal["start"]} none',
            f'.supplied {n["start"]} {literal["start"]}',
            query,
        )
        return key + ':' + sig

    def provide(self, n, env, query):
        fn = self.text(n['roles']['callee'])
        literal, helper, ty, key = self.fallbacks[fn]
        args = n['lists']['args']
        require(
            len(args) in (2, 3)
            and all(self.text(a).isidentifier() or self.text(a).isdigit() for a in args),
            'expected positional comparator call',
        )
        vals = [self.text(a) for a in args]
        default = literal['start']
        used = args[2][0] if len(args) == 3 else default
        option = f'(some {used})' if len(args) == 3 else 'none'
        if len(args) == 2:
            vals.append(key + '=' + helper)
        self.certificate(
            n,
            'ThorResolve',
            'call-default',
            f'.supply {n["start"]} {default} {option}',
            f'.supplied {n["start"]} {used}',
            query,
        )
        return fn + '(' + ','.join(vals) + ')'

    def type_term(self, name):
        aliases = []
        while name in self.aliases:
            pos, name = self.aliases[name]
            require(pos not in aliases, 'cyclic alias')
            aliases.append(pos)
        require(name in ('int', 'f64'), 'expected scalar type')
        tag = 1 if name == 'int' else 2
        t = f'(.base {tag})'
        for i in reversed(aliases):
            t = f'(.alias {i} {t})'
        return tag, t

    def resolve_call(self, n, actual, choices, query, rule):
        ty, term = self.type_term(actual)
        candidates = []
        hits = []
        for name in choices:
            defs = [t for t in self.ns if t['kind'] == 'Procedure' and self.proc(t) == name]
            require(len(defs) == 1, 'unknown procedure ' + name)
            d = defs[0]
            sig = re.fullmatch(r'(?:fn|proc)\(\w+:(\w+)\)->(\w+)', compact(self.text(d['roles']['type'])))
            require(sig, 'expected unary scalar overload')
            arg, a = self.type_term(sig[1])
            result, r = self.type_term(sig[2])
            candidates.append(f'(.mk {d["start"]} {a} {r} {boolean(bool(d.get("pure")))})')
            if arg == ty:
                hits.append((d['start'], result))
        require(len(hits) == 1, 'expected unique exact overload')
        x = site(span(n))
        self.certificate(
            n,
            'ThorResolve',
            rule,
            f'.app {x} {term} false [' + ','.join(candidates) + ']',
            f'.specialized {x} {hits[0][0]} {ty} {hits[0][1]}',
            query,
        )

    def overload(self, n, env, query):
        name = self.text(n['roles']['callee'])
        args = n['lists']['args']
        require(len(args) == 1, 'expected unary overload')
        cast = re.fullmatch(r'(\w+)\(\d+\)', compact(self.text(args[0])))
        require(cast, 'expected explicit scalar cast')
        self.resolve_call(n, cast[1], self.groups[name], query, 'names-scope')
        return name + '(' + self.render(args[0], env, query) + ')'

    def specialize(self, n, env, query):
        args = n['lists']['args']
        require(len(args) == 2, 'expected two ordinary arguments')
        a, b = args
        fn = self.text(n['roles']['callee'])
        x = self.render(a, env, query)
        f = self.text(b)
        ty = self.operand_type(n, a)
        self.resolve_call(n, ty, [f], query, 'call-query')
        j = next(k for k in self.names[span(n)] if self.ns[k]['kind'] == 'Call')
        h = '__result_call_' + str(j)
        self.support(
            n,
            '8' + h,
            h
            + '::proc($__Result:typeid,__arg_0:$__Arg_0,__arg_1:$__Arg_1,$__Output_0:typeid)->(__Output_0){return '
            + fn
            + '(__arg_0,__arg_1,__Result)}',
        )
        self.meta = True

        def witness(call):
            return '__meta.type_proc_return_type(type_of(__meta.procedure_of(' + call + ')),0)'

        q = self.render(a, env, True)
        inferred = witness(f + '(type_of((' + q + ')){})')
        output = witness(fn + '(' + q + ',' + f + ',' + inferred + ')')
        return h + '(' + ','.join((inferred, x, f, output)) + ')'


class Reader(Resolution):
    """Small independent evaluator. Values come exclusively from source.
    Re-read generated numeric literals into the Lean target term as well."""

    def extensions(self):
        super().extensions()
        self.constants = {}
        self.functions = {}
        self.switches = []
        self.materialized = False
        for j, n in enumerate(self.ns):
            if n['kind'] == 'CompileSwitchExpr':
                arms = n['cases']
                decl = self.ns[n['parent']]
                require(
                    decl['kind'] == 'Declaration'
                    and decl['parent'] == 0
                    and len(arms) == 2
                    and len(arms[0]['matches']) == 1
                    and not arms[1]['matches'],
                    'expected binary constant switch',
                )
                bs = [n['roles']['selector'], arms[0]['matches'][0], arms[0]['result'], arms[1]['result']]
                nums = tuple(self.natural(self.text(b)) for b in bs)
                self.constants[self.text(decl['lists']['names'][0])] = nums
                self.rules[span(n)] = ('constant_switch', j)
            if n['kind'] == 'Procedure':
                self.functions[self.proc(n)] = n
        for j, n in enumerate(self.ns):
            if n['kind'] in ('Run', 'Runtime'):
                self.rules[span(n)] = ('comptime', j)
            if n['kind'] == 'Call' and self.ns[n['parent']]['kind'] not in ('Run', 'Runtime'):
                f = self.functions.get(self.text(n['roles']['callee']))
                args = n['lists']['args']
                if f and f.get('pure') and len(args) == 1 and self.known(self.text(args[0])):
                    self.rules[span(n)] = ('comptime', j)

    def after_default(self, program):
        return super().after_default(program) + ''.join('\n' + s for s in self.switches)

    def known(self, x):
        return x in self.constants or re.fullmatch(r'(?:0|[1-9]\d{0,3})', x)

    def natural(self, x):
        require(re.fullmatch(r'(?:0|[1-9]\d{0,3})', x), 'expected a small unsigned decimal')
        return int(x)

    def constant_switch(self, n, env, query):
        decl = self.ns[n['parent']]
        x, p, y, z = self.constants[self.text(decl['lists']['names'][0])]
        data = f'.select (.branch {x} {p} {y} {z})'
        self.certificate(n, 'ThorPhase', 'phase-switch', data, data, query)
        helper = '__validate_switch_' + site(span(n))
        self.switches.append(
            f'''@(private="file")
{helper}::proc "contextless"($__selector:$__Selector)->bool{{
switch __selector {{
case {p}:
case:
}}
return true
}}'''
        )
        return (
            f'(({y} when (true when ((({x})==({p}))) else false) else {z}) when '
            f'(type_of({helper}({x}))==bool) else __expression_error_{n["start"]}_0_end)'
        )

    def comptime(self, n, env, query):
        kind = n['kind']
        call = n if kind == 'Call' else self.at(n['roles']['expr'], 'Call')
        name = self.text(call['roles']['callee'])
        args = call['lists']['args']
        require(name in self.functions and len(args) == 1, 'expected direct unary evaluator')
        arg = self.text(args[0])
        f = self.functions[name]
        if not f.get('pure'):
            return self.nested(n, call, f, self.natural(arg), query)
        if arg in self.constants:
            x, p, y, z = self.constants[arg]
            term = f'(.branch {x} {p} {y} {z})'
            value = y if x == p else z
        else:
            value = self.natural(arg)
            term = f'(.literal {value})'
        sig = re.fullmatch(r'fn\((\w+):int\)->int', compact(self.text(f['roles']['type'])))
        require(sig, 'expected scalar fn')
        expr = re.fullmatch(
            r'\{\s*(?:return[ \t]+)?' + sig[1] + r'\s*([*+])\s*(\d+)\s*;?\s*\}',
            self.text(f['roles']['body']),
        )
        require(expr, 'expected unary add or multiply')
        scale, bias = (self.natural(expr[2]), 0) if expr[1] == '*' else (1, self.natural(expr[2]))
        barrier = kind == 'Runtime'
        demand = 'explicitRun' if kind == 'Run' else 'optional'
        req = f'(.mk .{self.mode} .{demand} true true {boolean(barrier)} false)'
        src = f'.scalar {req} {term} {scale} {bias}'
        original = self.text(span(call))
        if kind == 'Run' or self.mode == 'override' or (not barrier and self.mode != 'required'):
            self.meta = True
            literal = self.pattern.var(r'\d+', 'folded value', str(value * scale + bias))
            dst = '.literal ' + literal
            output = (
                f'__meta.type_proc_return_type(type_of(__meta.procedure_of({original})),0)({literal})'
            )
        else:
            dst = f'.residual {term} {scale} {bias}'
            output = original
        self.certificate(
            n, 'ThorPhase', 'phase-run' if kind == 'Run' else 'phase-policy', src, dst, query
        )
        return output

    def nested(self, n, call, f, x, query):
        require(n['kind'] == 'Run', 'expected explicit evaluation')
        sig = re.fullmatch(r'proc\((\w+):int\)->\[\]\[\]int', compact(self.text(f['roles']['type'])))
        require(sig, 'expected nested slice producer')
        body = self.text(f['roles']['body'])
        # A straight-line producer of independently allocated singleton rows.
        # Admit no other statements and no alternate exits.
        lines = [s.strip() for s in body[1:-1].splitlines() if s.strip()]
        header = re.fullmatch(r'(\w+):=make\(\[\]\[\]int,(\d+)\)', compact(lines[0]) if lines else '')
        require(header, 'expected outer allocation')
        dest = header[1]
        size = self.natural(header[2])
        require(
            0 < size <= 64
            and len(lines) == 2 * size + 2
            and re.fullmatch('return[ \t]+' + dest, lines[-1]),
            'expected direct return of a bounded outer slice',
        )
        offsets = []
        for i in range(size):
            require(compact(lines[i + 1]) == f'{dest}[{i}]=make([]int,1)', 'unexpected row allocation')
            expr = re.fullmatch(fr'{dest}\[{i}\]\[0\]={sig[1]}(?:\+(\d+))?', compact(lines[1 + size + i]))
            require(expr, 'unexpected row initialization')
            offsets.append(self.natural(expr[1] or '0'))
        self.meta = self.materialized = True
        self.modules.add('pure')
        helper = self.pattern.var(r'__run_value_[0-9a-f]{12}_%s_%s' % span(n), 'materializer')
        stem = '__materialized_' + site(span(n)) + '_'
        outer = stem + '1'
        elem = '__meta.type_elem_type(__Result)'
        code = [
            helper + '::proc "odin"($__Result:typeid)->__Result{',
            f'{outer}:=__pure.allocate_slice(__Result,{size},true)',
        ]
        fields = []
        for i, k in enumerate(offsets):
            row = stem + str(i + 2)
            literal = self.pattern.var(r'\d+', 'materialized element', str(x + k))
            fields.append(literal)
            code.extend(
                [
                    f'{row}:=__pure.allocate_slice({elem},1,true)',
                    f'{row}[0]=__meta.type_elem_type({elem})({literal})',
                    f'{outer}[{i}]={row}',
                ]
            )
        self.support(n, '9' + site(span(n)), '\n'.join([*code, 'return ' + outer, '}']))
        self.certificate(
            n,
            'ThorPhase',
            'phase-run',
            f'.nested {x} {offsets}',
            '.blocks [' + ','.join(fields) + ']',
            query,
        )
        return (
            helper
            + '(__meta.type_proc_return_type(type_of(__meta.procedure_of('
            + self.text(span(call))
            + ')),0))'
        )
