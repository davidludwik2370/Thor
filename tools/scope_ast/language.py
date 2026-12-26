"""Independent source alphabets for Core 8.13a.

The pinned Odin compiler and core:odin/ast are two different languages of
nodes. Never identify them by ordinal, or by the packet's lossy 'Other'.
"""
import json
from pathlib import Path
import re

from . import catalog as cat
from .checks import require

ROOT = Path(__file__).resolve().parents[2]
TABLES = ROOT/'proofs/ThorGrammarTables.lean'

# Reviewed in declaration order. Keep separators as non-source alternatives.
COMPILER = """Ident Implicit Uninit BasicLit BasicDirective Ellipsis ProcGroup AsmGroup
ProcLit CompoundLit AsmTemplate AsmRegister AsmSpec AsmClobber AsmLabelDecl
AsmInstruction AsmMemoryTerm AsmMemoryOperand AsmRegisterGroup AsmDirective
_ExprBegin BadExpr TagExpr UnaryExpr BinaryExpr ParenExpr SelectorExpr ImplicitSelectorExpr
SelectorCallExpr IndexExpr DerefExpr SliceExpr CallExpr FieldValue EnumFieldValue
TernaryIfExpr TernaryWhenExpr OrElseExpr OrReturnExpr OrBranchExpr TypeAssertion
TypeCast AutoCast MatrixIndexExpr _ExprEnd _StmtBegin BadStmt EmptyStmt ExprStmt
AssignStmt _ComplexStmtBegin BlockStmt IfStmt WhenStmt ReturnStmt ForStmt RangeStmt
UnrollRangeStmt CaseClause SwitchStmt TypeSwitchStmt DeferStmt BranchStmt UsingStmt
_ComplexStmtEnd _StmtEnd _DeclBegin BadDecl ForeignBlockDecl Label ValueDecl PackageDecl
ImportDecl ForeignImportDecl _DeclEnd Attribute Field BitFieldField FieldList _TypeBegin
TypeidType HelperType DistinctType PolyType ProcType PointerType RelativeType
MultiPointerType ArrayType DynamicArrayType FixedCapacityDynamicArrayType StructType
UnionType EnumType BitSetType BitFieldType MapType MatrixType _TypeEnd""".split()

TOKEN_NAMES = """Invalid EOF Comment FileTag _LiteralBegin Ident Integer Float Imag Rune String
_LiteralEnd _OperatorBegin Eq Not Hash At Dollar Pointer Question Add Sub Mul Quo Mod
ModMod And Or Xor AndNot Shl Shr CmpAnd CmpOr MulMul _AssignOpBegin AddEq SubEq MulEq
QuoEq ModEq ModModEq AndEq OrEq XorEq AndNotEq ShlEq ShrEq CmpAndEq CmpOrEq _AssignOpEnd
Increment Decrement ArrowRight Uninit _ComparisonBegin CmpEq NotEq Lt Gt LtEq GtEq
_ComparisonEnd OpenParen CloseParen OpenBracket CloseBracket OpenBrace CloseBrace Colon
Semicolon Period Comma Ellipsis RangeFull RangeHalf BackSlash _OperatorEnd _KeywordBegin
import foreign package typeid when where if else for switch in not_in do case break
continue fallthrough defer return proc struct union enum bit_set bit_field map dynamic
auto_cast cast transmute distinct using context or_else or_return or_break or_continue
asm matrix _KeywordEnd Count""".split()

# The other ABI has no node for these forms. Labels appear as roles on
# several different statement forms. Enum field values belong to a type.
EXTRA = {'AsmGroup': ['boundary/native-asm'], 'AsmMemoryTerm': ['boundary/native-asm'],
         'Label': ['syntax/jump','syntax/scope'], 'EnumFieldValue': ['syntax/nominal','syntax/arguments']}
RENAMES = {'Uninit': 'Undef', 'CompoundLit': 'Comp_Lit', 'UnrollRangeStmt': 'Inline_Range_Stmt'}
SPLIT = {'Unary_Expr': ('CaseComparison','Unary'), 'Or_Return_Expr': ('OrPanic','OrReturn')}
COMPARE = ['Lt','Lt_Eq','Gt','Gt_Eq','Not_Eq']


def compiler_tokens(tokens):
    pairs = {n.replace('_','').lower():(n,v) for n,v in tokens.items()}
    require(len(pairs) == len(tokens), 'ambiguous tooling token')
    mapped = {}
    for k in TOKEN_NAMES:
        if k in ('BackSlash','Count'):
            continue
        match = ('B'+k if k.startswith('_') else 'Undef' if k=='Uninit' else k)
        v = pairs.pop(match.replace('_','').lower(),None)
        require(v is not None, f'unknown native token {k}')
        mapped[k] = v
    require(not pairs, 'unlinked tooling token')
    return mapped


def check_compiler(ast, tokens, vocabulary):
    def macro(text, name, marker):
        start = f'#define {name}_KINDS '+chr(92)+'\n'
        require(text.count(start)==1 and text.count(marker)==1, f'changed {name} macro')
        block,rest = text.split(start)[1].split(marker)
        # A detached suffix after a missing backslash must never count.
        lines = block.rstrip().splitlines()
        require(all(s.rstrip().endswith(chr(92)) for s in lines[:-1]) and
                not lines[-1].endswith(chr(92)), f'incomplete {name} macro')
        return block, ''.join(rest.split('};',1)[0].split())
    body,enum = macro(ast,'AST','enum AstKind : u16 {')
    require(enum == 'Ast_Invalid,#defineAST_KIND(_kind_name_,...)GB_JOIN2(Ast_,_kind_name_),AST_KINDS#undefAST_KINDAst_COUNT,',
            'unexpected compiler AST discriminants')
    found = re.findall(r'(?m)^\s*AST_KIND\((\w+),',body)
    require(found == COMPILER and body.count('AST_KIND(')==len(found), 'compiler AST variants changed')
    body,enum = macro(tokens,'TOKEN','enum TokenKind : u8 {')
    require(enum == '#defineTOKEN_KIND(e,s)eTOKEN_KINDS#undefTOKEN_KIND','unexpected token discriminants')
    found = re.findall(r'(?m)^\s*TOKEN_KIND\(Token_(\w+),\s*("[^"]*")\)',body)
    require([k for k,_ in found]==TOKEN_NAMES and body.count('TOKEN_KIND(')==len(found),
            'compiler token alternatives changed')
    expected = {k:v for k,(_,v) in compiler_tokens(vocabulary).items()}
    expected.update(BackSlash=chr(92), Count='')
    require({k:json.loads(s) for k,s in found}==expected, 'compiler token spelling changed')


def compact(text):
    return ''.join(re.sub(r'//[^\n]*','',text).split())


def check_visitor(visitor, expressions):
    # An unordered set of possible outputs would miss a swapped guard.
    for name,(yes,no) in SPLIT.items():
        body = visitor.split('case ^ast.'+name+':')
        expected = 'parser.thor_case_comparison(n.op.kind)' if name=='Unary_Expr' else 'n.token.text=="or_panic"'
        require(len(body)==2 and compact(body[1]).startswith(f'info.kind="{yes}"if{expected}else"{no}"'),
                f'visitor discriminant changed for {name}')
    fn = expressions.split('thor_case_comparison :: proc(kind: tokenizer.Token_Kind) -> bool {')
    require(len(fn)==2 and compact(fn[1].split('}',1)[0])=='return'+'||'.join('kind==.'+k for k in COMPARE),
            'case comparison operators changed')
    require('info:=Info{kind="Other",' in compact(visitor),'unknown default wire tag')


def check_rust(text, forms):
    parts = text.split('kinds! {')
    require(len(parts)==2 and '}' in parts[1], 'unrecognized Rust tag declaration')
    tags = [s.strip() for s in parts[1].split('}',1)[0].strip().rstrip(',').split(',')]
    require(len(tags)==len(set(tags)) and set(tags)==set(forms)|{'Other'}, 'Rust syntax tags changed')
    require('Unknown(Box<str>)' in compact(text) and '_=>Self::Unknown(name.into())' in compact(text),
            'Rust unknown tag handling changed')


def sdk(sdk_path, vocabulary):
    check_compiler((sdk_path/'src/parser.hpp').read_text(encoding='utf8'),
                   (sdk_path/'src/tokenizer.cpp').read_text(encoding='utf8'),vocabulary)


# Tokens may have several roles. These are candidate contexts, not a decision
# that a particular occurrence is well typed, reachable, or even well formed.
WORDS = {
    'unit': 'package', 'imports': 'import using', 'external': 'foreign',
    'poly': 'typeid where', 'selection': 'if else', 'static-selection': 'when',
    'switch': 'switch case', 'iteration': 'for in', 'scope': 'do defer',
    'jump': 'break continue fallthrough return', 'procedure': 'proc',
    'nominal': 'struct union enum bit_set bit_field distinct',
    'sequence': 'map dynamic matrix', 'conversion': 'auto_cast cast transmute',
    'names': 'context', 'optional': 'or_else or_return or_break or_continue',
    'unsafe': 'asm',
}


def lexical(vocabulary, contracts):
    roles = {'Invalid':['boundary/bad'], 'EOF':['syntax/unit'], 'Comment':['syntax/trivia'],
             'File_Tag':['annotation/file'], 'Ident':['syntax/names']}
    for k in 'Integer Float Imag Rune String'.split():
        roles[k] = ['syntax/literal']
    for kind, text in vocabulary.items():
        if kind in roles or kind.startswith('B_'):
            continue
        keys = ['syntax/'+name for name,group in WORDS.items() if text in group.split()]
        keys += [name for name,row in contracts.items()
                 if name.startswith(('operator/','role/')) and text in row['forms']]
        if text == '++':
            keys.append('spelling/unsupported-step')
        require(keys, f'no lexical route for {kind}')
        roles[kind] = keys
    return roles


def native_nodes(nodes, forms):
    def routes(k):
        if k in EXTRA:
            return EXTRA[k]
        normalized = RENAMES.get(k,k).replace('_','').lower()
        matches = [n for n in nodes if n.replace('_','').lower() == normalized]
        require(len(matches)==1, f'unaccounted compiler form {k}')
        return forms[matches[0]]
    return {n:routes(n) for n in COMPILER if not n.startswith('_')}


def render(manifest):
    # Keep the two sides of every comparison separate. Do not regenerate
    # an input domain from the destination keys (loss of an entire branch).
    cases = manifest['contracts']
    gram = manifest['grammar']
    nodes = manifest['sdk']['nodes']
    tokens = manifest['sdk']['tokens']
    require(list(nodes)==cat.SDK_NODES and list(tokens)==cat.SDK_TOKENS, 'SDK order changed')
    require(manifest['sdk']['unions']==cat.SDK_UNIONS, 'changed SDK unions')
    require({r for c in cases.values() for r in c['rules']}==set(manifest['judgments']),
            'rule coverage changed')
    # A contract may be more general than the rule for one of its
    # alternatives. Losing even one required judgment is a regression.
    for name, group in [('forms','syntax'), ('operators','operator')]:
        for label, route in gram[name].items():
            routes = [v for k,v in cases.items() if k.startswith(group+'/') and label in v['forms']]
            require(len(routes)==1 and set(route['rules']) <= set(routes[0]['rules']),
                    f'incomplete {name} rule links for {label}')
    for label, route in gram['punctuation'].items():
        key = 'role/'+label
        require(key in cases and route['tokens']==cases[key]['forms'] and
                set(route['rules']) <= set(cases[key]['rules']), f'changed punctuation role {label}')
    for label, rules in gram['flags'].items():
        key = 'flag/'+label
        require(key in cases and [label]==cases[key]['forms'] and rules==cases[key]['rules'],
                f'changed flag contract {label}')
    tags = {tag:[k] for k,c in cases.items() if k.startswith('syntax/') for tag in c['forms']}
    require(len(tags)==sum(len(c['forms']) for k,c in cases.items() if k.startswith('syntax/'))
            and set(tags)==set(gram['forms']), 'syntax cases no longer partition the wire')
    tags['Other'] = ['effect/unclassified']
    forms = {}
    for name, choices in nodes.items():
        if name in SPLIT:
            require(choices==list(SPLIT[name]), f'changed alternatives for {name}')
        else:
            require(len(choices)==1, f'unreviewed alternatives for {name}')
        forms[name] = [k for tag in choices for k in (tags[tag] if tag in tags else [tag])]
    native = native_nodes(nodes, forms)
    roles = lexical(tokens,cases)
    cpp = {n:roles[tool] for n,(tool,_) in compiler_tokens(tokens).items() if tool in roles}
    cpp['BackSlash'] = ['syntax/trivia']
    flags = {t:['flag/'+t] for t in gram['flags']}
    for table in (tags,flags,forms,native,roles,cpp):
        require(all(row and all(k in cases for k in row) for row in table.values()), 'empty or unknown route')
    lines = ['-- Generated by python3 -m tools.scope_ast.language --write from the reviewed inventory.',
             'namespace ThorGrammarTables', '', 'abbrev Sheet := List (String × List String)', '']
    def literal(x):
        if isinstance(x,tuple):
            return '(' + ','.join(map(literal,x)) + ')'
        if isinstance(x,list):
            return '[' + ','.join(map(literal,x)) + ']'
        return json.dumps(x,ensure_ascii=False)
    def table(key, ty, items):
        lines.append('def '+key+' : '+ty+' :=\n  ['+',\n   '.join(map(literal,items))+']\n')
    def rows(name, data):
        table(name,'Sheet',sorted(data.items()))
    def domain(name, names):
        table(name,'List String', names)
    rows('judgments',{k:v['obligations'] for k,v in manifest['judgments'].items()})
    rows('members',{k:v['forms'] for k,v in cases.items()})
    rows('links',{k:v['rules'] for k,v in cases.items()})
    rows('sdkUnions',cat.SDK_UNIONS)
    domain('nodeNames',cat.SDK_NODES)
    domain('compilerNames',['Invalid',*COMPILER,'COUNT'])
    domain('compilerTokenNames',TOKEN_NAMES)
    table('toolTokens','List (String × String)',tokens.items())
    domain('operators',gram['operators'])
    domain('features',gram['flags'])
    for key, data in [('wire',tags),('flagCases',flags),('tooling',forms),('compiler',native),
                      ('tokens',roles),('compilerTokens',cpp)]:
        rows(key,data)
    return '\n'.join(lines+['end ThorGrammarTables',''])


def check(manifest, path=TABLES):
    require(path.read_text(encoding='utf8')==render(manifest),
            'stale Lean grammar inventory, review python3 -m tools.scope_ast.language --write')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    data = json.loads((ROOT/'docs/validation/translation-cases.json').read_text(encoding='utf8'))
    if parser.parse_args().write:
        TABLES.write_text(render(data),encoding='utf8')
    check(data)
