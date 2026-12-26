"""Reduce only known compiler boilerplate in an emitted single-file Odin unit.

The normalized bytes are embedded in the certificate. This adapter is part of
the trusted boundary; Lean still checks all actual accesses and cleanup sites.
"""
import re

if __package__:
    from .check_vet_source import require
else:
    from check_vet_source import require


# Generated source locations in diagnostics include the temporary path. Accept
# string literals only in these slots, never skip an arbitrary failure branch.
STRING = r'"(?:[^"\\\n]|\\.)*"'
HELPER = re.compile(
    r'^__or_panic_(?P<start>\d+)_(?P<end>\d+) :: proc "odin"\(\$__Result: typeid\) -> __Result \{\n'
    r'__optional_(?P=start)_value_0, __optional_(?P=start)_status := make\('
    r'(?P<type>\[\](?:int|u8)),\s*(?P<size>\d+)\)\n'
    r'if !__optional.succeeded\(__optional_(?P=start)_status\) \{ __optional.failure\('
    r'__optional_(?P=start)_status,' + STRING + r',\{' + STRING + r',\d+,\d+,' + STRING +
    r'\},false\) \}\nreturn __optional_(?P=start)_value_0\n\}\n', re.M)
CALL = re.compile(
    r'__or_panic_(\d+)_(\d+)\(type_of\(make\((\[\](?:int|u8)),\s*(\d+)\) '
    r'or_else __optional.failure_contextless\(false,"",\{\}\)\)\)')
IMPORT = re.compile(r'^import __(?:meta "base:intrinsics"|optional "__thor_runtime:optional"|'
                    r'scoped "__thor_runtime:scoped")$', re.M)


def normalize(odin):
    prefixes = set(re.findall(r'__thor_[0-9a-f]{12}_', odin))
    require(len(prefixes) <= 1, 'ambiguous private namespace in emitted Odin')
    require(not re.search(r'\b__(?!thor_)', odin), 'unexpected private name')
    if prefixes:
        odin = odin.replace(prefixes.pop(), '__')
    imports = IMPORT.findall(odin)
    require(len(imports) == len(set(imports)), 'duplicate private import')
    odin = IMPORT.sub('', odin)
    helpers = {}

    def helper(m):
        key = m[1], m[2]
        require(key not in helpers, 'duplicate allocation wrapper')
        helpers[key] = (m[3], m[4])
        return ''

    def allocate(m):
        require(helpers.pop((m[1], m[2]), None) == (m[3], m[4]),
                'allocation wrapper and call disagree')
        return f'__make({m[3]}, {m[4]})'

    if '__optional' in odin:
        require('import __optional "__thor_runtime:optional"' in imports, 'missing optional runtime')
    if '__scoped' in odin:
        require('import __scoped "__thor_runtime:scoped"' in imports, 'missing cleanup runtime')
    require('__make' not in odin and '__cap' not in odin, 'reserved replay name')
    odin = CALL.sub(allocate, HELPER.sub(helper, odin))
    require(not helpers and '__optional' not in odin and '__or_panic' not in odin,
            'unmatched allocation wrapper in emitted Odin')
    odin = re.sub(r'__scope_allocator_(\d+)', r'__cap\1', odin)
    require(odin.isascii() and not re.search(r'["#@~]|//|/\*', odin), 'unsupported Odin construct')
    return odin.strip().encode('ascii')


def pure(odin, name, offset):
    """Check the scratch frame and promotion of a single []int to []int leaf.
    Generated validators and runtime primitives are trusted separately.
    """
    prefixes = set(re.findall(r'__thor_[0-9a-f]{12}_', odin))
    require(len(prefixes) == 1 and not re.search(r'\b__(?!thor_)', odin),
            'expected one private prefix')
    unit = odin.replace(prefixes.pop(), '__')
    require('import __pure "__thor_runtime:pure"' in unit, 'expected the pure runtime')
    if '__scoped' in unit:
        require('import __scoped "__thor_runtime:scoped"' in unit, 'expected the scoped runtime')
    defs = list(re.finditer(r'(?m)^\s*'+name+r'\s*::\s*proc\s*\(\s*(\w+)\s*:\s*\[\]int\s*\)'
                            r'\s*->\s*\[\]int\s*\{', unit))
    require(len(defs) == 1, 'expected a single []int to []int pure leaf')
    arg = defs[0][1]
    unit = unit[defs[0].end():]
    p = f'__pure_{offset}_'
    scratch = f'__pure_scratch_{offset}'
    validator = (r'__pure_validate_[a-f0-9]+\(' + re.escape('type_of('+arg+')') +
                 r',false,true,false,0," \[__pure_type_site_\d+_\d+\]"\)\s*'
                 r'__pure_validate_[a-f0-9]+\(\[\]int,true,true,false,0,'
                 r'" \[__pure_type_site_\d+_\d+\]"\)\s*')
    lines = [
        f'{scratch}:__pure.Scratch',
        f'__pure.scratch_init(&{scratch})',
        f'defer __pure.scratch_destroy(&{scratch})',
        f'context.allocator=__pure.scratch_allocator(&{scratch})',
        'context.temp_allocator=context.allocator',
        (p+'body::proc('+p+'slot_0:^$'+p+'slot_0_T,'+p+'procedure:string,'+
         p+'allocator:$'+p+'allocator_T,'+arg+':[]int)->('+p+'result_0:[]int){'),
        'defer{'+p+'slot_0^=__pure.promote('+p+'result_0,'+p+'allocator)}',
    ]
    opening = (r'\s*'+p+r'allocator:=context\.allocator\s*'+validator+
               r'\s*'.join(map(re.escape,lines)))
    start = re.match(opening,unit)
    require(start, 'unexpected scratch, argument or promotion sequence')
    unit = unit[start.end():]
    closing = ['}', f'{p}slot_0_value:[]int',
               f'{p}body(&{p}slot_0_value,#procedure,{p}allocator,{arg})',
               f'return {p}slot_0_value','}']
    end = re.search(r'\s*'.join(map(re.escape,closing)), unit)
    require(end, 'missing result forwarding')
    body = unit[:end.start()]
    result = p+'result_0'
    pattern = (r'\{'+result+r'=(\w+);return transmute\(type_of\('+result+r'\)\)'+result+r'\}')
    body, count = re.subn(pattern, r'return \1', body)
    require(count > 0 and p not in body and not re.search(r'["#@~]|//|/\*',body),
            'unsupported generated return')
    body = body.replace('__pure.checked_make(', 'make(')
    body = re.sub(r'__scope_allocator_(\d+)', r'__cap\1', body)
    return ('fn('+arg+':[]int)->[]int {'+body+'}').encode('ascii')
