"""8.13a. Exercise independent alphabets, generated classifications and native offsets."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests.test_translation_frontend import modules
from tools import translation_assumptions as claims
from tools.check_vet_source import kernel
from tools.scope_ast import language as lang

ROOT = lang.ROOT
TOKEN_ROUNDTRIP = '''package main
import t "thor:tokenizer"

main :: proc() {
    names := [3]string{"firstcustom", "middlecustom", "lastcustom"}
    t.custom_keyword_tokens = names[:]
    lexer: t.Tokenizer
    t.init(&lexer, "firstcustom middlecustom lastcustom", "sample.thor")
    base := u32(t.Token_Kind.B_Custom_Keyword_Begin)
    for name, i in names {
        token := t.scan(&lexer)
        if u32(token.kind) != base+1+u32(i) { panic("ordinal") }
        if t.to_string(token.kind) != name || t.token_to_string(token) != name { panic("round trip") }
    }
    invalid := [5]u32{base-1, base, base+4, base+65537, 0xffff_ffff}
    for n in invalid {
        if t.to_string(t.Token_Kind(n)) != "Invalid" { panic("invalid keyword") }
    }
    t.custom_keyword_tokens = nil
    if t.to_string(t.Token_Kind(base+1)) != "Invalid" { panic("empty keyword table") }
    if t.to_string(.Return) != "return" { panic("builtin keyword") }
}
'''


class Language(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = json.loads((ROOT/'docs/validation/translation-cases.json').read_bytes())

    def test_theorems_and_separating_cases(self):
        with kernel(tuple(modules('ThorGrammarClosure'))) as (run, _):
            run('tests/translation_language.lean')

    def test_proof_dependencies(self):
        for root, dependencies in claims.GRAMMAR.items():
            groups = claims.ROOTS[root]
            binders = [dict(name=x,proposition=key in claims.PROPOSITIONS)
                       for key,group in groups.items() for x in group.split()]
            deps = {}
            for name in sorted(dependencies | {root}):
                deps.setdefault(name.split('.')[0],[]).append(name)
            row = dict(module=root.split('.')[0],binders=binders,dependencies=deps)
            claims.review(row,root,groups,set(deps))
            for name in sorted(dependencies):
                module = name.split('.')[0]
                changed = {**deps,module:[s for s in deps[module] if s != name]}
                with self.subTest(root=root,removed=name),self.assertRaisesRegex(ValueError,'missing grammar'):
                    claims.review(dict(row,dependencies=changed),root,groups,set(deps))

    def test_token_ordinal_in_native_profiles(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)/'main.odin'
            source.write_text(TOKEN_ROUNDTRIP, encoding='utf8')
            for profile in ([], ['-disable-assert'],
                            ['-o:speed','-disable-assert','-no-bounds-check','-no-type-assert']):
                with self.subTest(profile=profile):
                    subprocess.run([os.environ.get('THOR_ODIN','odin'),'run',source,'-file',
                                    '-collection:thor='+str(ROOT/'frontend'),*profile],
                                   cwd=tmp,timeout=180,check=True)

    def test_recomputed_inventory(self):
        lang.check(self.manifest)
        self.assertEqual(len(self.manifest['judgments']),94)
        self.assertEqual(len(self.manifest['contracts']),333)
        # Swapping two destinations keeps both sets and both counts.
        for key in ['wire','rule','unknown','homonym','token','case','overlay','goal','config','union',
                    'form-link','operator-link','flag-link','role-link']:
            copy = deepcopy(self.manifest)
            cases = copy['contracts']
            if key == 'wire':
                a,b = cases['syntax/iteration']['forms'], cases['syntax/scope']['forms']
                a[0],b[0] = b[0],a[0]
            elif key == 'rule':
                cases['role/expand']['rules'] = cases['operator/power']['rules']
            elif key == 'unknown':
                del cases['effect/unclassified']
            elif key == 'homonym':
                cases['options/vet']['forms'].remove('using-stmt')
            elif key == 'token':
                copy['sdk']['tokens']['Mul_Mul'] = '*'
            elif key == 'case':
                copy['sdk']['nodes']['Unary_Expr'].reverse()
            elif key == 'overlay':
                del copy['grammar']['flags']['MatrixColumnMajor']
            elif key == 'goal':
                copy['judgments']['eval-order']['obligations'].remove('interaction')
            elif key == 'config':
                cases['policy/build']['forms'].remove('debug')
            elif key == 'form-link':
                copy['grammar']['forms']['Unary']['rules'].append('fn-named')
            elif key == 'operator-link':
                copy['grammar']['operators']['**']['rules'].append('format-fields')
            elif key == 'role-link':
                copy['grammar']['punctuation']['write']['tokens'].remove('=')
            elif key == 'flag-link':
                copy['grammar']['flags']['ImplicitReturn'] = ['program-odin']
            elif key == 'union':
                copy['sdk']['unions']['Any_Stmt'].pop()
            with self.subTest(key=key), self.assertRaises(ValueError):
                lang.check(copy)

    def test_contexts_and_crosswalk(self):
        data = self.manifest
        roles = lang.lexical(data['sdk']['tokens'],data['contracts'])
        self.assertEqual(set(roles['Mul_Mul']),{'role/expand','operator/power'})
        self.assertEqual(set(roles['Pointer']),{'role/prefix','role/suffix'})
        self.assertEqual(set(roles['Xor']),{'role/declaration','role/prefix','operator/set-or-bitwise'})
        self.assertEqual(set(roles['Increment']),{'operator/concat','spelling/unsupported-step'})
        self.assertEqual(roles['Decrement'],['role/unsupported-step'])
        self.assertEqual(set(roles['In']),{'syntax/iteration','operator/membership'})
        nodes = data['sdk']['nodes']
        mapped = lang.native_nodes(nodes,nodes)
        self.assertEqual(mapped['UnrollRangeStmt'],['Range'])
        self.assertEqual(mapped['Uninit'],['Unsafe'])
        self.assertEqual(mapped['CompoundLit'],['Compound'])
        self.assertEqual(mapped['Label'],['syntax/jump','syntax/scope'])
        self.assertEqual(mapped['AsmGroup'],['boundary/native-asm'])
        self.assertEqual(mapped['EnumFieldValue'],['syntax/nominal','syntax/arguments'])
        for missing in ['Field_Value','Selector_Call_Expr','Tag_Expr']:
            with self.subTest(missing=missing), self.assertRaises(ValueError):
                lang.native_nodes({k:v for k,v in nodes.items() if k!=missing},nodes)

    def test_changed_visitor_or_rust_reader(self):
        visitor = (ROOT/'frontend/main.odin').read_text(encoding='utf8')
        expr = (ROOT/'frontend/parser/thor_expressions.odin').read_text(encoding='utf8')
        reader = (ROOT/'rust/src/kind.rs').read_text(encoding='utf8')
        forms = self.manifest['grammar']['forms']
        lang.check_visitor(visitor,expr)
        lang.check_rust(reader,forms)
        for before,after in [('kind="Other"', 'kind="Branch"'), ('"or_panic"','"or_return"'),
                             ('"CaseComparison" if','"Unary" if')]:
            with self.subTest(before=before),self.assertRaises(ValueError):
                lang.check_visitor(visitor.replace(before,after),expr)
        with self.assertRaises(ValueError):
            lang.check_visitor(visitor,expr.replace('.Not_Eq','.Cmp_Eq'))
        for mutation in ['UnknownVariant,', 'Other, Other,', '']:
            with self.subTest(mutation=mutation),self.assertRaises(ValueError):
                lang.check_rust(reader.replace('Other,',mutation),forms)
        with self.assertRaises(ValueError):
            lang.check_rust(reader.replace('Self::Unknown(name.into())','Self::Other'),forms)

    def test_native_variants_on_binary_only_sdks(self):
        # The release audit separately checks the pinned source checkout.
        # Supply the declaration shapes here so binary SDKs can exercise
        # additions, removed alternatives, detached lines and changed spelling.
        def block(name, cases, enum):
            return ('#define '+name+'_KINDS '+chr(92)+'\n'+(' '+chr(92)+'\n').join(cases)+'\n'+enum)
        ast = block('AST',['AST_KIND('+x+', "field", Token)' for x in lang.COMPILER],
                    'enum AstKind : u16 { Ast_Invalid, #define AST_KIND(_kind_name_, ...) '
                    'GB_JOIN2(Ast_, _kind_name_), AST_KINDS #undef AST_KIND Ast_COUNT, };')
        vocab = self.manifest['sdk']['tokens']
        spell = {k:v for k,(_,v) in lang.compiler_tokens(vocab).items()}
        spell.update(BackSlash=chr(92),Count='')
        tokens = block('TOKEN',['TOKEN_KIND(Token_'+k+', '+json.dumps(spell[k])+')' for k in lang.TOKEN_NAMES],
                       'enum TokenKind : u8 { #define TOKEN_KIND(e, s) e TOKEN_KINDS #undef TOKEN_KIND };')
        lang.check_compiler(ast,tokens,vocab)
        for changed in [ast.replace('Ast_COUNT,','Ast_New, Ast_COUNT,'),
                        ast.replace('AsmGroup,','NewGroup,'),ast.replace('MatrixType,','StructType,'),
                        ast.replace(' '+chr(92)+'\nAST_KIND(Label,','\nAST_KIND(Label,')]:
            with self.assertRaises(ValueError):
                lang.check_compiler(changed,tokens,vocab)
        for old,new in [('Token_BackSlash','Token_Count'),('"**"','"*"'),('Token_in,','Token_or,')]:
            with self.subTest(token=old),self.assertRaises(ValueError):
                lang.check_compiler(ast,tokens.replace(old,new),vocab)
