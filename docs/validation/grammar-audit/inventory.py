"""Generate a review index. This is a drift check, not a proof by counting names."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
F = ROOT / 'frontend'
# Classify by principal job. A routine may also participate in other gates.
GROUPS = {
    'frontier': 'parse_file is_package_name_reserved parse_source filename_excluded',
    'lexical': '''read_rune advance_rune peek_rune peek_byte skip_whitespace is_letter is_digit
        scan_comment scan_file_tag scan_identifier scan_string scan_raw_string digit_val scan_escape
        scan_rune scan_number scan seek scan_interpolated is_newline token_to_string to_string
        is_literal is_operator is_assignment_operator is_keyword next_semicolon''',
    'headers': 'get_build_os_from_string get_build_arch_from_string parse_file_tags match_build_tags',
    'boundaries': '''end_pos peek_token_kind peek_token skip_possible_newline skip_possible_newline_for_literal
        next_token0 consume_comment consume_comment_group consume_comment_groups advance_token
        expect_token expect_token_after expect_operator allow_token end_of_line_pos
        expect_closing_brace_of_field_list expect_closing_token_of_field_list
        expect_closing_parentheses_of_field_list is_non_inserted_semicolon is_blank_ident_string
        is_blank_ident_token is_blank_ident_node is_semicolon_optional_for_node
        record_optional_semicolon expect_semicolon new_blank_ident parse_ident''',
    'expressions': '''token_precedence binary_continues parse_inlining_or_tailing_operand parse_operand
        is_literal_type parse_value parse_elem_list parse_literal_value parse_call_expr
        empty_selector_expr parse_atom_expr parse_expr parse_unary_expr parse_binary_expr
        parse_expr_list parse_lhs_expr_list parse_rhs_expr_list thor_membership_range_follows
        thor_parse_membership_rhs thor_parse_fallback_paren parse_interpolation
        thor_comprehension_follows parse_comprehension thor_case_comparison thor_case_list
        parse_switch_expression''',
    'types': '''parse_type_or_ident parse_type new_ast_field convert_to_ident_list is_token_field_prefix
        parse_field_prefixes check_field_flag_prefixes parse_var_type check_procedure_name_list
        parse_ident_list parse_field_list parse_results string_to_calling_convention parse_proc_tags
        is_expr_generic is_field_list_generic parse_proc_type thor_signature_token
        thor_fn_follows thor_fn_has_results thor_set_type_follows parse_set_type''',
    'bindings': '''parse_attribute parse_foreign_block_decl parse_foreign_block parse_foreign_decl
        parse_simple_stmt parse_value_decl thor_record_owner thor_record_separator parse_import_decl''',
    'control': '''parse_stmt_list parse_block_stmt parse_when_stmt convert_stmt_to_expr parse_if_stmt
        parse_control_statement_semicolon_separator parse_for_stmt parse_case_clause parse_switch_stmt
        parse_unrolled_for_loop parse_stmt parse_body convert_stmt_to_body thor_typed_for_follows
        thor_parse_typed_for_header thor_for_condition_has_separator thor_exprs_run
        thor_fn_expression_start thor_fn_literal_at_tail thor_fn_rewind_list thor_fn_rewind
        thor_fn_tail_expression thor_fn_implicit_return parse_compile_switch''',
    'projection': 'span spans attributed_start visit thor_span thor_spans thor_call',
    'opaque-syntax': '''parse_asm_register parse_asm_operand parse_asm_operands parse_asm_ident
        parse_asm_instruction parse_asm_signature parse_asm_spec parse_asm_template''',
    'later-or-support': '''collect_error collect_warning main worker_request read_frame_part write_frame_part
        default_warning_handler default_error_handler warn error default_parser fix_advance_to_next_stmt
        expect_semicolon_newline_error file_redeclarations _global_keyword_spin_lock
        _global_keyword_spin_unlock keyword_hash keyword_lut_init init offset_to_pos'''
}
# Each missing result is assigned once. A successful parse still needs a proof.
MISSES = {
    'types': 'enum-base global-enum soa global-soa simd global-simd packed-record global-align union global-union by-ptr global-by-ptr global-subtype',
    'control': 'label loop-label fallthrough reverse unroll',
    'expressions': 'auto-assert directive',
    'bindings': 'global-names inline',
    'projection': 'type-assert-flag',
}
# Top-level procedure definitions only. Skip #type aliases and proc groups.
PROC = re.compile(r'^(\w+)[ \t]*::[ \t]*(?!#type\b)(?:#[\w_]+[ \t]+)*proc\s*\(',re.M)
# All explicitly named AST arms of the native visitor. This excludes the
# default Other branch, whose faithfulness is itself a separate obligation.
ARMS = {
    'frontier': 'File Package_Decl',
    'expressions': """Auto_Cast Basic_Directive Basic_Lit Binary_Expr Call_Expr Comp_Lit Deref_Expr
        Field_Value Ident Implicit Implicit_Selector_Expr Index_Expr Matrix_Index_Expr Or_Branch_Expr
        Or_Else_Expr Or_Return_Expr Paren_Expr Proc_Group Selector_Expr Slice_Expr Ternary_If_Expr
        Ternary_When_Expr Type_Assertion Type_Cast Unary_Expr""",
    'types': """Array_Type Bit_Field_Field Bit_Field_Type Bit_Set_Type Distinct_Type Dynamic_Array_Type
        Ellipsis Enum_Type Field Field_List Fixed_Capacity_Dynamic_Array_Type Helper_Type Map_Type
        Matrix_Type Multi_Pointer_Type Pointer_Type Poly_Type Proc_Type Struct_Type Typeid_Type Union_Type""",
    'bindings': """Assign_Stmt Attribute Foreign_Block_Decl Foreign_Import_Decl Import_Decl
        Proc_Lit Using_Stmt Value_Decl""",
    'control': """Block_Stmt Branch_Stmt Case_Clause Defer_Stmt Expr_Stmt For_Stmt If_Stmt Range_Stmt
        Return_Stmt Switch_Stmt Type_Switch_Stmt Unroll_Range_Stmt When_Stmt""",
    'opaque-syntax': 'Asm_Template Undef'
}

# Group by the first place a missing production would need attention.
JUDGMENTS = {
    'lexical': 'Lexical Grouped Lines',
    'headers': 'Preamble Headers Prepared',
    'boundaries': 'Stop Ending Closing Terminates',
    'expressions': """Scalar ArgEnd Actuals Subscript Generator GeneratedValue GeneratedBindings
        GeneratedSource Collection ExitWord Post InfixRhs Operators FormatTrace Interpolated Embedded
        UnaryWord Primary CaseTest CaseTests ArmEnding Arms SwitchForm Selector Head ExprValues""",
    'types': """ElementType Binders FieldPrefix Fallback Anonymous ListMode FieldEnd Layout TypeSuffix Ty
        BitMember BitMembers TypeParams VariantList RecordField RecordFields Slot Slots Signature Labels
        Tagged Conditions Calling ExplicitType""",
    'bindings': """Selection Imports Picks Names ValueTerm Procedure InlineRoutine Routine Initializer
        Entry Decorations Variable LocalBinding Phrase Body""",
    'control': """Returns Sentence Rows Members LoopName LoopVar Iterates ArmBody Branches SwitchSubject
        HeaderStmt Prologue GuardExpr PostStmt ForClauses Command CodeBlock""",
    'local-source': '''Name Group Halt Initializers Delimiter Clause Declaration Locals Earlier
        Within Fields TypeText ValueText ListText Written SequenceText''',
    'frontier': 'Entries FileSyntax Dialect FileEvidence',
    'projection': 'TriviaBytes TokenGaps MarkKind MarkSequence PositionEvidence',
}


def assign(rows, names):
    assigned = [name for group in rows.values() for name in group.split()]
    if sorted(assigned) != sorted(names):
        raise ValueError(('review changed inventory',set(assigned)^set(names)))
    return {key:sorted(value.split()) for key,value in rows.items()}


def inventory():
    paths = sorted(p for p in F.rglob('*.odin') if not p.name.endswith('_test.odin'))
    texts = {str(p.relative_to(ROOT)):p.read_text() for p in paths}
    proc = {}
    for path, s in texts.items():
        for match in PROC.finditer(s):
            name = match[1]
            proc.setdefault(name,[]).append(f"{path}:{s.count(chr(10),0,match.start())+1}")
    counts = Counter(name for group in GROUPS.values() for name in group.split())
    if set(proc) != set(counts) or set(counts.values()) != {1}:
        raise ValueError(('review changed procedure list', sorted(set(proc)^set(counts))))
    groups = {group:[site+' '+name for name in names.split() for site in proc[name]]
              for group,names in GROUPS.items()}
    code = texts['frontend/main.odin']
    visitor = code[code.index('visit :: proc'):code.index('main :: proc')]
    types = sorted(set(re.findall(r'\^ast\.(\w+)', '\n'.join(
        line.split(':',1)[0] for line in visitor.splitlines() if line.strip().startswith('case ')))))
    def fields(record):
        body = code.split(record+' :: struct {',1)[1].split('\n}',1)[0]
        return [part.strip() for line in body.splitlines() if ':' in line
                for part in line.split(':',1)[0].split(',')]
    grammar = '\n'.join((ROOT/'proofs'/name).read_text()
                        for name in ['ThorFrontGrammar.lean', 'ThorLocalSource.lean'])
    # Descriptive only. This surfaces places to generalize without treating
    # every occurrence as a separate obligation.
    syntax = {}
    for match in re.finditer(r'^inductive (\w+)[^\n]*(?:\n(?!  \|)[^\n]+)*? where\n((?:  \|[^\n]*\n|    [^\n]*\n|\n)+)',grammar,re.M):
        names = re.findall(r'(?:^  | )\| (\w+)', match[2], re.M)
        if names:
            syntax[match[1]]=names
    if sorted(syntax) != sorted(re.findall(r'^inductive (\w+)',grammar,re.M)):
        raise ValueError('review changed Lean declaration layout')
    results = json.loads((HERE/'results.json').read_text())
    cases = json.loads((HERE/'cases.json').read_text())
    missing = {key[5:] for key,v in results.items() if key.startswith('thor/') and v!='match'}
    reviewed = [case for group in MISSES.values() for case in group.split()]
    if set(reviewed)!=missing or len(reviewed)!=len(missing):
        raise ValueError(('review changed examples',set(reviewed)^missing))
    if set(cases)!={key[5:] for key in results if key.startswith('thor/')}:
        raise ValueError('rerun cases')
    inputs = [*paths, *(ROOT/'proofs'/('ThorFront'+n+'.lean') for n in ['Grammar','Parse','Lex','Parser']),
              ROOT/'proofs/ThorLocalSource.lean',ROOT/'tests/translation_local_source.lean',
              ROOT/'tests/test_translation_parser.py',ROOT/'tests/test_translation_frames.py',
              HERE/'cases.json',HERE/'Gap.lean',HERE/'Constructors.lean',HERE/'replay.py',HERE/'results.json']
    return dict(procedure_count=sum(map(len,groups.values())),procedures=groups,
                explicit_visitor_types=assign(ARMS,types),export_fields={r:fields(r) for r in ['Info','Output']},
                grammar_families=assign(JUDGMENTS,syntax),grammar_constructors=syntax,misses={k:v.split() for k,v in MISSES.items()},
                sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs})


if __name__=='__main__':
    print(json.dumps(inventory(),indent=2))
