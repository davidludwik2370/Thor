"""The branch audit must notice changes hidden inside an existing tag."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import translation_scope as scope


class Scope(unittest.TestCase):
    def test_scope_kinds(self):
        review = scope.coverage.load_review()
        for tag in ('UnionType','SwitchBreak','Branch','Comment','SelectorCall'):
            changed = deepcopy(review)
            del changed['syntax'][tag]
            with self.subTest(tag=tag), self.assertRaisesRegex(ValueError,'unreviewed grammar tags'):
                scope.grammar(changed)

    def test_surface(self):
        review = scope.coverage.load_review()
        expected = json.loads(scope.BASE.read_text(encoding='utf8'))
        rules = {r['id']: r for r in scope.spec.read()}
        linked, missing = set(), set()
        def inspect(tag, path, refs, ids):
            for name in ids:
                linked.add(name)
                if not set(expected['contracts'][name]['rules']) <= set(refs):
                    missing.add((tag, name))
        actual = scope.generate(review, rules, inspect)
        self.assertFalse(missing)
        required = {'render','dialect','basic',*scope.catalog.RUST_CASES}
        self.assertEqual(linked, {key for key in expected['contracts'] if key.split('/')[0] in required})
        self.assertEqual(actual, expected)
        self.assertEqual(expected['grammar']['native']['Or_Return_Expr'], ['OrPanic','OrReturn'])
        self.assertIn('optional-return', expected['grammar']['forms']['OrReturn']['rules'])
        self.assertIn('switch-skip', expected['grammar']['forms']['SwitchBreak']['rules'])

    def test_unclassified_case(self):
        for remove in ('Binary', 'Return', 'OrReturn', 'Index'):
            review = deepcopy(scope.coverage.load_review())
            del review['syntax'][remove]
            with self.subTest(remove), self.assertRaisesRegex(ValueError,'unreviewed grammar tags'):
                scope.grammar(review)

    def test_roadmap(self):
        rules = scope.spec.read()
        text = (scope.ROOT/'docs/validation/translation-completion.md').read_text(encoding='utf8')
        stages = scope.spec.assignments(rules,text)
        self.assertEqual(stages['program-odin'], 2)
        self.assertEqual(stages['emit-assignment'], 3)
        self.assertEqual(stages['emit-certificate'], 10)
        for wrong in (text.replace('### 11.', '### 10.'),
                      text.replace('This covers `program-selection`,', 'This covers'),
                      text.replace('This covers `program-selection`', 'This covers `program-odin`')):
            with self.assertRaises(ValueError):
                scope.spec.assignments(rules, wrong)

    def test_unknown_operator(self):
        with patch.dict(scope.PREC, {'new_op': 11}):
            with self.assertRaisesRegex(ValueError, 'unclassified expression'):
                scope.punctuation()

    def test_same_length_branch(self):
        review = scope.coverage.load_review()
        path = 'rust/src/access.rs'
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            file = root/path
            file.parent.mkdir(parents=True)
            file.write_text('fn emit(){ if a < b {} }')
            first = scope.collect(root, review, [('rust/src/access.rs','emit','if','1:14-1:19')])
            file.write_text('fn emit(){ if a > b {} }')
            second = scope.collect(root, review, [('rust/src/access.rs','emit','if','1:14-1:19')])
            self.assertNotEqual(first, second)

    def test_nested_rust(self):
        folder = scope.ROOT/'dist'
        folder.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=folder) as tmp:
            path = Path(tmp,'nested.rs')
            path.write_text('''
                fn test(x: Option<i32>) {
                    if let Some(y) = x {
                        match y {
                            i if i < 0 => return,
                            _ => if y != 0 && y < 9 { emit!("if empty"); },
                        }
                    }
                }
            ''')
            rows = list(scope.rust_cases(scope.ROOT, [path.relative_to(scope.ROOT).as_posix()]))
            kinds = [k for _,_,k,_ in rows]
            self.assertEqual(kinds.count('if'), 2)
            self.assertEqual(kinds.count('arm'), 2)
            self.assertEqual(kinds.count('fallthrough'), 2)
            self.assertTrue({'guard','short-circuit','macro','exit'} <= set(kinds))

    def test_odin_literal(self):
        source = b'p :: proc() { /* case */ if flag { emit("for") } else { return } }'
        kinds = [kind for _,_,kind,_ in scope.odin_cases('a.odin',source)]
        self.assertEqual(kinds, ['proc','if','else','return'])


class CaseContracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.review = scope.coverage.load_review()
        cls.rules = {row['id']:row for row in scope.spec.read()}
        cls.manifest = json.loads(scope.BASE.read_text(encoding='utf8'))
        cls.parser = ''.join((scope.ROOT/'frontend/parser'/name).read_text(encoding='utf8')
                             for name in ('parser.odin', 'local_plan.odin', 'precedence.odin'))

    def test_judgments_and_rejection(self):
        contracts = self.manifest['contracts']
        self.assertEqual(set(self.rules), {k for row in contracts.values() for k in row['rules']})
        for key, row in contracts.items():
            with self.subTest(case=key):
                self.assertTrue(row['meaning'].strip())
                self.assertTrue(row['forms'])
                self.assertEqual(set(row['obligations']),
                                 {name+'/'+part for name in row['rules'] for part in self.rules[name]['open']})
                for name in row['rules']:
                    self.assertIn(name+'/extent', row['obligations'])
                    self.assertEqual(self.rules[name]['reject'], self.manifest['judgments'][name]['reject'])
        for key in ('reject', 'rule'):
            rules = deepcopy(self.rules)
            rules['contract-take'][key] = ' '
            with self.subTest(missing=key), self.assertRaisesRegex(ValueError, 'incomplete judgment'):
                scope.checks.contracts(self.review, scope.grammar(self.review), rules)
        rules = dict(self.rules, new_feature=self.rules['fn-input'])
        with self.assertRaisesRegex(ValueError, 'missing case contract'):
            scope.checks.contracts(self.review, scope.grammar(self.review), rules)
        review = deepcopy(self.review)
        review['goals']['contract-take'].remove('extent')
        with self.assertRaisesRegex(ValueError, 'contract-take'):
            scope.checks.contracts(review, scope.grammar(review), self.rules)
        self.assertIn('index-sequence/representation',contracts['render/indexed-store']['obligations'])
        self.assertIn('emit-assignment/interaction',contracts['render/indexed-store']['obligations'])

    def test_dialect_case_identity_follows_separator(self):
        rows = self.manifest['contracts']
        guard = rows['dialect/parser-4140']
        emitted = rows['dialect/parser-4138']
        self.assertEqual(guard['rules'], ['binding-immutable', 'tool-errors'])
        self.assertEqual(emitted['rules'], ['binding-immutable', 'names-location'])
        for entry, fragment in [(guard, 'if immutable && !p.thor'),
                                (emitted, 'append(&p.declaration_separators,')]:
            path, line = entry['forms'][0].rsplit(':', 1)
            source = (scope.ROOT/path).read_text(encoding='utf8')
            self.assertIn(fragment, source.splitlines()[int(line)-1])

    def test_partitions(self):
        for rows in (scope.catalog.FORMS, scope.catalog.EXCEPTIONS, scope.catalog.LIBRARY):
            members = {n for _, group, _, _ in rows for n in group.split()}
            for wrong in (rows + [rows[0]], rows[1:]):
                with self.assertRaisesRegex(ValueError, 'review'):
                    scope.checks.partition('case', members, wrong)
        forms = self.manifest['grammar']['forms']
        self.assertNotIn('Other', forms)
        self.assertIn('effect/unclassified', self.manifest['contracts'])
        self.assertEqual(self.manifest['sdk']['nodes']['Inline_Range_Stmt'],
                         self.manifest['grammar']['native']['Unroll_Range_Stmt'])
        self.assertEqual(self.manifest['sdk']['nodes']['Bad_Stmt'], ['boundary/bad'])
        self.assertEqual(self.manifest['sdk']['nodes']['Branch_Stmt'], ['Branch'])

    def test_sdk_alternatives_and_order(self):
        def union(name, nodes):
            return name+' :: union {\n'+',\n'.join('^'+n for n in nodes)+',\n}\n'
        ast = ''.join(union(k, v) for k,v in scope.catalog.SDK_UNIONS.items())
        ast += 'Inline_Range_Stmt :: Unroll_Range_Stmt\n'
        tokens = 'Token_Kind :: enum u32 {' + ','.join(scope.catalog.SDK_TOKENS) + ',COUNT,B_Custom_Keyword_Begin=COUNT+1,}'
        scope.checks.sdk_declarations(ast, tokens)
        for changed in (ast.replace('^Ident,', '^Ident,^Fresh,', 1),
                        ast.replace('^Ident,', '^Ident,^Ident,', 1),
                        ast.replace('Unroll_Range_Stmt', 'Range_Stmt'),
                        ast.replace('Any_Stmt :: union {', 'Any_Stmt :: union {^Ident,'),
                        ast.replace('Any_Expr :: union {', 'Any_Expr :: union {^Empty_Stmt,'),
                        ast + union('Any_Extra', ['Ident'])):
            with self.assertRaisesRegex(ValueError, 'SDK'):
                scope.checks.sdk_declarations(changed, tokens)
        a,b = scope.catalog.SDK_TOKENS[:2]
        for changed in (tokens.replace(a+','+b, b+','+a), tokens.replace('COUNT,','Fresh,COUNT,'),
                        tokens.replace('COUNT,','COUNT,Fresh,'),tokens.replace('COUNT+1','COUNT+2')):
            with self.assertRaisesRegex(ValueError, 'Token_Kind'):
                scope.checks.sdk_declarations(ast, changed)

    def test_parser_edits_and_guards(self):
        scope.checks.parser_edits(self.parser)
        for changed in (self.parser.replace('name, start, finish}', 'name, finish, start}'),
                        self.parser.replace('finish := start + len(sep.text)', 'finish := start'),
                        self.parser.replace('is_mutable, immutable = thor_record_separator',
                                            'immutable, is_mutable = thor_record_separator'),
                        self.parser.replace('start+2,text="proc"', 'start+3,text="proc"'),
                        self.parser.replace('marker.pos.offset', 'origin.pos.offset'),
                        self.parser.replace('end_pos(gt).offset, ":="','end_pos(gt).offset, ":>"')):
            with self.assertRaisesRegex(ValueError, 'parser edit'):
                scope.checks.parser_edits(changed)
        scope.checks.precedence(self.parser, self.manifest['sdk']['tokens'], scope.PREC)
        for changed in (self.parser.replace('case .Increment:', 'case .Increment, .Add:')
                                   .replace('case .Add, .Sub,', 'case .Sub,'),
                        self.parser.replace('!p.allow_range { return 0 }','p.allow_range { return 0 }'),
                        self.parser.replace('p.expr_level < 0 && !p.allow_in_expr', 'p.expr_level <= 0 && !p.allow_in_expr'),
                        self.parser.replace('if p.thor { return 8 }', 'if p.thor { return 7 }'),
                        self.parser.replace('if p.thor { return 8 }', 'if !p.thor { return 8 }')):
            with self.assertRaisesRegex(ValueError, 'precedence'):
                scope.checks.precedence(changed, self.manifest['sdk']['tokens'], scope.PREC)
        scan = scope.scan_source
        scope.checks.dialect('new.odin', b'// p.thor\ns :: "p.thor"', scan)
        with self.assertRaisesRegex(ValueError, 'dialect'):
            scope.checks.dialect('new.odin', b'f :: proc() { if p.thor {} }', scan)

    def test_contextual_links(self):
        grammar = self.manifest['grammar']
        for op in ('|','&','~','-','!=','==','in','not_in'):
            self.assertIn('collection-set',grammar['operators'][op]['rules'])
        self.assertIn('expr-power',grammar['operators']['**']['rules'])
        self.assertNotIn('expr-power',grammar['punctuation']['expand']['rules'])
        self.assertIn('optional-return',grammar['forms']['OrReturn']['rules'])
        self.assertNotIn('optional-return',grammar['forms']['OrPanic']['rules'])
        self.assertIn('collection-set',self.manifest['contracts']['render/range']['rules'])

    def test_unclassified_context(self):
        for kind in ('operators','punctuation','flags'):
            grammar = scope.grammar(self.review)
            grammar[kind]['unclassified'] = next(iter(grammar[kind].values()))
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, 'review'):
                scope.checks.contracts(self.review, grammar, self.rules)

    def test_documented_surface(self):
        source = scope.reference.REFERENCE.read_text(encoding='utf8')
        for category in ('attr', 'dir', 'file', 'vet', 'analysis', 'feature'):
            anchor = '<a id="'+category+'-'
            for changed in (source.replace(anchor,'<a id="other-',1), source+anchor+'added"></a>'):
                with self.subTest(category=category), self.assertRaises(ValueError):
                    scope.checks.documented(changed)

    def test_basic_and_claim_alternatives(self):
        basic = (scope.ROOT/'runtime/basic/basic.thor').read_bytes()
        scope.checks.basic_declarations(basic+b'\n// fake :: proc(){}\n', scope.scan_source)
        with self.assertRaisesRegex(ValueError, 'basic declaration'):
            scope.checks.basic_declarations(basic+b'\nnew_helper :: proc(){}\n', scope.scan_source)
        readme = (scope.ROOT/'README.md').read_text(encoding='utf8')
        source = (scope.ROOT/'rust/src/memory_claim.rs').read_text(encoding='utf8')
        with self.assertRaisesRegex(ValueError, 'implemented ownership clause'):
            scope.checks.clauses(readme, source.replace('"read"=>Access::Read', '"peek"=>Access::Read'))
        with self.assertRaisesRegex(ValueError, 'documented ownership clause'):
            scope.checks.clauses(readme.replace('.owns(dst, data)', '.claim(dst, data)'), source)

    def test_closed_rust_inputs(self):
        for wrong in ('module:fresh', 'invoke:unseen', 'definition:unseen', 'nested:other::format',
                      'attribute:new','derive:New', 'emit:Code::raw', 'fragment:raw',
                      'native:rust/src/lower.rs#new_choice', 'opaque'):
            with self.subTest(kind=wrong), self.assertRaisesRegex(ValueError,'unreviewed|unknown|opaque'):
                scope.checks.rust_inputs(scope.ROOT, self.review, [('rust/src/lower.rs','f',wrong,'1:0-1:2')])
        dispatch = [('rust/src/lower.rs','render_inner','dispatch',f'{line}:0-{line}:1')
                    for line in scope.catalog.ROUTES]
        for wrong in (dispatch[1:], dispatch[::-1], dispatch+[dispatch[-1]]):
            with self.assertRaisesRegex(ValueError,'ordered dispatch'):
                scope.checks.rust_inputs(scope.ROOT, self.review, wrong)

    def test_nested_template_and_dynamic_helpers(self):
        directory = scope.ROOT/'dist'
        directory.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=directory) as folder:
            path = Path(folder,'templates.rs')
            path.write_text('''
                fn emit() {
                    let text = format!("{}", if enabled { self.module("sets") } else { self.native(name) });
                    json!({"v": other::format!("hidden!()")});
                    let out = vec![Code::generated(text); count];
                    let words = include_str!("words.txt");
                    let unknown = include_str!(concat!("a","b"));
                }
            ''')
            key = path.relative_to(scope.ROOT).as_posix()
            events = list(scope.rust_cases(scope.ROOT, [key]))
        kinds = [k for _,_,k,_ in events]
        self.assertTrue({'then','else','module:sets','native:'+key+'#emit','emit:Code::generated',
                         'nested:other::format','include:words.txt','opaque'} <= set(kinds))
        self.assertNotIn('nested:hidden',kinds)
