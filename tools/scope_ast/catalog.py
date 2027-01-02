"""Reviewed stage 1 cases. No inventory is inferred from the candidate compiler.

Rows give a stable local ID, the spellings sharing that case, its obligations,
and the required distinction. Each linked language rule supplies both the
positive judgment and the conditions for rejecting a derivation.
"""

# Any_Node members not matched directly by frontend/main.odin. The AST union
# is independently checked against the selected SDK, including any aliases.
EXCEPTIONS = [
    ('package', 'Package', 'program-selection', 'An aggregate of files. Check membership and package identity separately from file syntax.'),
    ('comment', 'Comment_Group', 'names-location', 'Trivia can affect positions and separation. Never introduce a value or skip an active file tag.'),
    ('selector-call', 'Selector_Call_Expr', 'names-scope eval-order', 'Recover the receiver and the paired call. Preserve the receiver once and the selected operation.'),
    ('empty', 'Empty_Stmt', 'program-odin', 'An empty statement performs no action. Keep statement boundaries and source coordinates.'),
    ('bad', 'Bad_Expr Bad_Stmt Bad_Decl', 'tool-errors', 'Recovery nodes cannot justify a successful translation.'),
    ('tags', 'Tag_Expr Tag_Stmt Relative_Type', 'program-odin tool-errors', 'Subject to native acceptance. Decline unmodeled tags or removed types even if the tooling parser constructs a node.'),
    ('native-asm', 'Asm_Spec Asm_Register Asm_Clobber Asm_Label Asm_Label_Decl Asm_Instruction Asm_Memory_Operand Asm_Register_Group Asm_Directive',
     'program-odin', 'Outside behavioral verification. Preserve the native region and its bindings or decline the translation claim.'),
]
ALIASES = {}

# Independent partition of the reader family. The per-form references in the
# syntax review refine these common requirements, including private overlays.
FORMS = [
    ('unit', 'File Package', 'program-selection', 'Use only active files and the declared package. Preserve file boundaries.'),
    ('trivia', 'Comment', 'names-location', 'Preserve token separation, line boundaries and locations.'),
    ('imports', 'Import Using', 'names-import names-using', 'Check the package, namespace, selection and visibility at each use.'),
    ('external', 'ForeignBlock ForeignImport', 'program-odin emit-resources', 'Preserve linkage and native paths. A foreign body requires an external contract.'),
    ('attributes', 'Attribute', 'program-odin contract-check', 'Classify each element before removing any. Retain native neighbors.'),
    ('storage', 'Declaration Assignment', 'eval-order emit-assignment', 'Distinguish initialization from replacement. Keep ordered targets, discards and result arity.'),
    ('names', 'Ident Selector Implicit ImplicitSelector', 'names-scope', 'Use the selected declaration or contextual member, never just the spelling.'),
    ('arguments', 'Field FieldValue Fields', 'call-default program-odin', 'Keep names, groups, tags, passing convention, default positions and field order.'),
    ('poly', 'PolyType TypeidType', 'call-type fn-specialize', 'Distinguish the type parameter, a type identifier and its concrete instantiation.'),
    ('nominal', 'DistinctType HelperType EnumType UnionType StructType BitFieldType BitSetType', 'program-odin', 'Preserve type identity, representation, tags, explicit values, fields and layout.'),
    ('sequence', 'ArrayType DynamicArrayType MapType MatrixType', 'program-odin', 'Keep element and key types, dimensions, fixed capacity, layout and stride policy.'),
    ('pointer', 'PointerType MultiPointerType Deref', 'storage-access program-odin', 'Keep pointer category and referent. A pointer does not imply permission or a live owner.'),
    ('procedure', 'Procedure ProcedureType ProcedureGroup', 'program-odin fn-callback fn-specialize', 'Keep purity, calling convention, overload set, parameter and result signatures.'),
    ('extension-set', 'SetType', 'collection-set', 'Lower the contextual set type only in its type position. Keep ordinary uses of the identifier.'),
    ('directives', 'Directive', 'program-odin emit-policy', 'Preserve directive operands and their evaluation phase. Classify source-sensitive directives separately.'),
    ('unsafe', 'Unsafe', 'program-odin', 'Preserve undefined initialization or native assembly syntax. Never infer a defined value or a safety guarantee.'),
    ('literal', 'Literal Compound', 'emit-conversion program-odin', 'Preserve typed values, contextual conversion and field association. Distinguish data from a type.'),
    ('format', 'Interpolation', 'format-fields format-life', 'Retain nested expression order, escaping, format options and result lifetime.'),
    ('unary', 'Unary Paren', 'program-odin eval-order', 'Respect grouping, prefix expansion, sign and address formation. Parentheses do not evaluate a second time.'),
    ('binary', 'Binary', 'program-odin eval-order', 'Select the rule by operator, context and operand types. Preserve precedence and associativity.'),
    ('conversion', 'AutoCast Cast TypeAssertion', 'emit-conversion program-odin', 'Distinguish contextual conversion, explicit conversion, reinterpretation and checked type assertion.'),
    ('call', 'Call SelectorCall', 'eval-order call-site', 'Preserve the chosen callee, receiver, supplied arguments and omitted positions.'),
    ('spread', 'Ellipsis', 'program-odin expr-extrema', 'Distinguish variadic declaration from expansion. Preserve the number and order of actual values.'),
    ('location', 'Index Slice MatrixIndex', 'index-sequence index-view program-odin', 'Distinguish scalar address, load, interval, map and multi-index operations. Preserve native cases.'),
    ('iteration', 'For Range', 'eval-exit loop-typed', 'Preserve initializer, iterable, test, body, post, iteration mode and target labels.'),
    ('collection', 'Comprehension ComprehensionBody', 'collection-build', 'Keep each iterator binding, guard, output and insertion in its original iteration.'),
    ('selection', 'Ternary If', 'eval-choice', 'Only the selected runtime path contributes effects.'),
    ('static-selection', 'When WhenExpr', 'phase-policy', 'Only the selected compile-time path contributes to the program.'),
    ('switch', 'Switch TypeSwitch Case CaseComparison', 'program-odin switch-compare', 'Keep selector, arm order, type bindings, default and permitted fallthrough.'),
    ('results', 'SwitchExpr SwitchResults SwitchBreak', 'switch-result switch-skip', 'Check result positions and separate skipped stores from a normal value or a loop jump.'),
    ('optional', 'OrElse FallbackList OrReturn OrBranch OrPanic', 'eval-choice eval-exit', 'Check the status representation and execute the failure path only on failure.'),
    ('scope', 'Block ExpressionStatement Defer', 'eval-order eval-defer', 'Keep scope, statement effects and exactly the cleanup registrations reached.'),
    ('jump', 'Branch Return', 'eval-exit', 'Carry targets, result positions, snapshots and pending cleanup across the exit.'),
    ('run', 'Run Runtime', 'phase-run phase-policy', 'Distinguish mandatory evaluation, optional folding and a runtime boundary.'),
    ('static-switch', 'CompileSwitch CompileSwitchExpr', 'phase-switch', 'Preserve selection and distinguish statement from value context.'),
]

# These are the ONLY forms recognized as extensions of the shared token
# vocabulary. Contextual words retain the native meaning in other positions.
SPELLINGS = [
    ('immutable', ':> typed-marker', 'binding-immutable call-site', 'A declaration separator or automatic metadata default. A typed marker replaces only the final greater-than token.'),
    ('scoped', '~:= ~:> suffix-tilde', 'scope-owner', 'Register release at the binding scope for either spacing. A binary tilde is still xor.'),
    ('imports', 'import-star import-slash import-blank', 'names-import', 'Distinguish wildcard import, selected names and suppression of a namespace.'),
    ('function', 'fn', 'fn-input fn-callback fn-tail', 'Only a signature in the designated position introduces a pure procedure or procedure type.'),
    ('collection', 'set', 'collection-set', 'Recognize set syntax contextually. Preserve ordinary names and indexing otherwise.'),
    ('string', 'f-quoted f-raw', 'format-fields', 'Nest expressions inside valid fields and retain quoting mode and escaped delimiters.'),
    ('power-store', '**=', 'expr-power emit-assignment', 'Use full operator text despite the native multiply-assignment token kind.'),
    ('unpack', 'prefix-**', 'program-odin eval-order', 'Preserve native prefix expansion. It is distinct from right-associative power.'),
    ('panic', 'or_panic', 'optional-panic program-migration', 'Use the Thor failure operator in Thor mode only. Preserve migrated identifier identity.'),
    ('unsupported-step', 'prefix-++ postfix-++ --', 'tool-errors', 'Reject increment and decrement operations. Thor infix double plus means concatenation.'),
    ('undefined', '---', 'program-odin', 'Native undefined initialization is a distinct token. It is not a decrement or a defined zero.'),
]

# Static inputs consumed by the CLI frontend. Some never get separate AST tags.
EDITS = [
    ('field-permission', '', 'binding-slice', 'Erase the slice marker after checking the declared access.'),
    ('metadata', ':=', 'call-site', 'Represent the automatic parameter with a native default. Preserve caller identity.'),
    ('procedure', 'proc', 'fn-input fn-callback', 'Translate the fn spelling only after identifying a pure signature.'),
    ('scoped', '', 'scope-owner', 'Remove the marker without changing the name or its release obligation.'),
    ('immutable', '=', 'binding-immutable', 'Retain a runtime binding while erasing only the Thor separator.'),
]

# Explicit treatment of declaration attributes, directives and file tags.
# Reference headings are checked bidirectionally. Names in custom attributes
# follow the native acceptance policy rather than an implicit Thor rule.
ANNOTATIONS = [
    ('thor-attributes', '@(unused @(vet_ignore @(no_alloc @(contract', 'attr-unused attr-ignore attr-no-alloc contract-check', 'Check the individual Thor clauses and their placement before erasure.'),
    ('phase', '#run #runtime #switch', 'phase-run phase-policy phase-switch', 'Preserve the required, forbidden or branch-specific compile-time execution mode.'),
    ('permission', '#ro #mut', 'binding-slice', 'Apply only to the declared slice input. Distinguish a required writable view from a protected one.'),
    ('source', '#file #line #directory #procedure #location #caller_location #caller_expression #branch_location', 'names-location call-site', 'Observe original source identity and call position across expansions.'),
    ('resource', '#load #load_directory #load_hash #exists', 'emit-resources', 'Rebase only resource paths. Keep resource identity and presence observations.'),
    ('policy', '#assert #panic #bounds_check #no_bounds_check #type_assert #no_type_assert #config #defined', 'emit-policy eval-trap', 'Preserve phase, configured checks, active expressions and failure behavior.'),
    ('native', '#must_tail #min_field_align #max_field_align #raw_union #no_nil #simple #all_or_none #packed #optional_allocator_error #optional_ok #shared_nil #align #align_stack #any_int #by_ptr #byte #c_vararg #clobber #column_major #const #force_inline #force_no_inline #hash #no_alias #no_broadcast #no_init #nop #partial #post #pre #preserve #pure #reverse #row_major #simd #skip #soa #soa_split #sparse #subtype #type #unroll #volatile', 'program-odin', 'Retain native directive attachment, typing, layout, mode and acceptance conditions.'),
    ('file', '#+analysis #+build #+build-project-name #+feature #+ignore #+lazy #+no-instrumentation #+private #+test #+vet', 'program-selection emit-policy attr-no-alloc', 'Honor header scope, file selection, explicit features, per-file policy and no-allocation checks.'),
    ('legacy', '@(deferred @(force #field_align #maybe #relative #no_copy #no_capture #include #define #load_or #if #else #else_if #elif #end #endif', 'program-odin tool-errors', 'Use the documented native restriction, rejection or deprecation. Never invent a Thor replacement.'),
    ('metadata', '@(align @(builtin @(cold @(default_calling_convention @(deferred_in @(deferred_in_by_ptr @(deferred_in_out @(deferred_in_out_by_ptr @(deferred_none @(deferred_out @(deferred_out_by_ptr @(deprecated @(disabled @(enable_target_feature @(entry_point_only @(export @(extra_linker_flags @(fast_math @(fini @(futex @(futex_parameter @(ignore_duplicates @(init @(instrumentation_enter @(instrumentation_exit @(link_name @(link_prefix @(link_section @(link_suffix @(linkage @(no_instrumentation @(no_sanitize_address @(no_sanitize_memory @(no_sanitize_thread @(objc_class @(objc_superclass @(objc_context_provider @(objc_implement @(objc_is_class_method @(objc_ivar @(objc_selector @(objc_name @(objc_type @(optimization_mode @(priority_index @(private @(raddbg_type_view @(require @(require_results @(require_target_feature @(rodata @(static @(synchronizes @(synchronizes_shared @(tag @(test @(thread_local', 'program-odin', 'Keep native attribute names, values, order and declaration attachment under the selected SDK.'),
]

# A toolchain primitive has a narrow contract. Local macro bodies are
# reviewed declarations, with separately indexed definition and use sites.
MACROS = [
    ('render', 'early typed render_plan::early render_plan::typed', 'emit-policy eval-order', 'Inspect each handler body and preserve the generated eligibility gates, order and terminal result.'),
    ('tags', 'kinds', 'program-odin', 'Generate the same spelling in the enum, parser and comparison arms. Preserve unknown names as unknown.'),
    ('intern', 'known', 'names-scope', 'Intern only an exact string match. The fallback owns the original spelling.'),
    ('reuse', 'same_prefix', 'phase-cache binding-slice', 'Require agreement for all prior keys and no additional key in the prefix before reusing permission facts.'),
    ('publish', 'run', 'tool-errors', 'Native publishing tool arguments are outside expression translation. Keep their order and propagate failures.'),
    ('definition', 'macro_rules', 'program-odin', 'Require a reviewed local definition and account for every use and embedded invocation.'),
    ('match', 'matches', 'program-odin', 'Test the pattern and guard once with Rust matching semantics. Preserve the enclosing case distinction.'),
    ('text', 'format write concat stringify', 'emit-private names-location', 'Assemble fragments in the specified order. Treat formatting arguments as expressions and preserve corresponding source ranges.'),
    ('data', 'json serde_json::json vec', 'program-odin', 'Preserve element order, argument evaluation and data schema. Do not infer evidence from serialized labels.'),
    ('build', 'include_str cfg env', 'program-selection phase-cache', 'Declare embedded inputs and configuration dependencies. Refresh affected identities on a change.'),
    ('state', 'thread_local', 'emit-tracing', 'Profiling state is private to the compiler. It must not change language outcomes.'),
    ('failure', 'panic unreachable assert assert_eq', 'tool-errors', 'A failed compiler check is not a successful translation. A disabled assertion cannot remove a required operation.'),
    ('output', 'print println eprint eprintln', 'tool-errors', 'Keep diagnostics and reporting separate from emitted program bytes.'),
]
RUST_ATTRIBUTES = [
    ('build', 'cfg path', 'program-selection', 'Review each selected module and the target-specific alternatives.'),
    ('representation', 'derive serde default', 'program-odin', 'Preserve declared identity, ordering and serialization. Validate any derived data before relying on it.'),
    ('internal', 'test doc forbid track_caller inline', 'tool-errors', 'Retain the build or diagnostic role. These cannot supply a translation proof.'),
]
DERIVES = [
    ('identity', 'Clone Copy Default Debug Eq PartialEq Hash PartialOrd Ord', 'names-scope', 'Use standard structural operations on the declared fields. Preserve type and declaration identity.'),
    ('encoding', 'Serialize Deserialize serde::Deserialize', 'program-odin', 'Use the specified representation and decoding checks. Decline unsupported inputs.'),
]

# Ordered top-level statements of Renderer::render_inner. Keys are source
# anchors. The review also records the span and digest of each statement.
# Locations with no old branch entry supply their own rule links.
ROUTES = {
    1285: ('node', 'Read the node in the current file and expansion context.'),
    1286: ('kind', 'Dispatch by the recorded form, preserving the spelling of unknown forms.'),
    1287: ('early-rules', 'Apply the early syntax gates in order. Only a decline reaches the next probe.'),
    1288: ('runtime', 'Respect the runtime barrier, mandatory constant positions and explicit override.'),
    1299: ('filter-attributes', 'Keep every unrelated element in order. Drop an empty attribute shell.'),
    1317: ('attribute-key', 'Copy a metadata key without resolving it as a captured variable.'),
    1324: ('config-name', 'Leave the first config operand as the original configuration key.'),
    1333: ('rebase', 'Render a computed resource operand once and retain its original base.'),
    1340: ('blocked', 'A selected blocked operation must retain its diagnostic.'),
    1345: ('logical', 'Substitute only the matching logical number expansion.'),
    1350: ('switch-value', 'Use the corresponding selector or arm temporary in its own scope.'),
    1355: ('witness', 'Use a comprehension witness only in its type query.'),
    1362: ('result-type', 'Observe the ordered result signature without executing the call.'),
    1365: ('fold', 'Distinguish specialization, unbound, skipped and evaluated inputs, including fallback policy.'),
    1400: ('source', 'Resolve source directives before changing names or locations.'),
    1403: ('ignored', 'Substitute the correct private slot for a checked discard.'),
    1410: ('fallback', 'Supply all required fallback positions, including discards.'),
    1413: ('interval', 'Handle interval membership before a general container lookup.'),
    1420: ('big-storage', 'Preserve the owning and borrowed roles of checked number operations.'),
    1423: ('pure-memory', 'Keep the explicit effect and cleanup of the selected memory operation.'),
    1426: ('terminating-statement', 'Keep a diverging builtin terminal without moving cleanup into its path.'),
    1454: ('conditional-check', 'Carry the selected specialization error or ownership body through conditional compilation.'),
    1481: ('auto-cast', 'Use the expected type in a checked conversion.'),
    1486: ('local-type', 'Preserve local type identity inside the checked procedure.'),
    1493: ('conversion', 'Keep representation checks separate from numeric conversions.'),
    1505: ('operands', 'Apply checks to the selected operands without duplicating evaluations.'),
    1512: ('procedure', 'Preserve the identity of the enclosing source procedure.'),
    1524: ('body', 'Select the correct ownership body, mandatory error or checked result wrapper.'),
    1554: ('signature', 'Retain callback restrictions across a rewritten signature.'),
    1559: ('result-field', 'Resolve a result query or owned field without changing order or type.'),
    1565: ('temporary-frame', 'Collect expression-owned formatting temporaries at the correct boundary.'),
    1575: ('type-place', 'Do not turn invalid indexing of a type into a runtime address.'),
    1581: ('typed-rules', 'Apply the typed gates after destination classification, preserving error and fallback.'),
    1582: ('typed-arithmetic', 'Choose eligible record or arbitrary precision arithmetic before scalar fallback.'),
    1585: ('big-arithmetic', 'Apply large-number operations only to eligible values.'),
    1590: ('power-store', 'Preserve one destination evaluation for power assignment and the correct temporary lifetime.'),
    1593: ('temporary-expression', 'Respect the lifetime of temporary expressions in Thor value contexts.'),
    1596: ('pure-return', 'Preserve a terminating tail or deliver the owned result exactly once.'),
    1612: ('switch-target', 'Propagate all positions to the selected declaration, store or return.'),
    1617: ('switch-expr', 'Deliver the selected values in the expected result context.'),
    1620: ('comparison', 'Use a single selector for ordered comparisons.'),
    1623: ('compile-switch', 'Select only the active compile-time case.'),
    1626: ('comprehension', 'Construct the requested collection with the specified iteration and insertion order.'),
    1629: ('call', 'Separate dependent defaults from spread reductions and ordinary calls.'),
    1637: ('extrema', 'Apply spread extrema only after dependent defaults decline.'),
    1642: ('indexed-store', 'Capture locations before evaluating the right side and committing stores.'),
    1647: ('typed-loop', 'Preserve declared value and index types and required narrowing checks.'),
    1652: ('frame-isolation', 'Isolate a procedure from enclosing temporary frames.'),
    1660: ('checked-call', 'Bind the checked target with its actual arguments and result contract.'),
    1667: ('format', 'Render each field once and capture only planned temporaries.'),
    1687: ('optional', 'Keep optional and ordinary multi-result calls in their lazy fallback position.'),
    1732: ('identifier', 'Respect captures, shadowing and exclusions for member and label names.'),
    1763: ('range', 'Retain native iteration and any required converted binding.'),
    1766: ('set', 'Select set operations only on resolved set types.'),
    1771: ('array', 'Preserve literal length and element inference.'),
    1776: ('binary', 'Distinguish membership, concatenation, power and string repetition from native operators.'),
    1779: ('concatenation', 'Preserve left and right operand order in concatenation.'),
    1782: ('power', 'Choose exponentiation only for the power operator.'),
    1785: ('repeat', 'Require a string operand before replacing ordinary multiplication.'),
    1792: ('panic', 'Keep the failure-only branch of or_panic.'),
    1795: ('format-check', 'Reject floating inputs to the resolved integer grouper without capturing shadowed names.'),
    1821: ('subscript', 'Separate checked element access, view and native indexing.'),
    1827: ('readonly-plan', 'Only promote eligible immutable data.'),
    1828: ('child-context', 'Propagate type and phase hints without introducing a runtime read.'),
    1829: ('ternary', 'Preserve the guard and exactly one selected arm.'),
    1875: ('replacement-list', 'Start a fresh list for this node.'),
    1876: ('switch-argument', 'Select the exact argument that receives switch results.'),
    1881: ('children', 'Keep all child spans and choose switch, owned or ordinary rendering per child.'),
    1895: ('omissions', 'Insert omitted defaults, caller metadata and callbacks only at their designated positions.'),
    1896: ('tail', 'Add exactly one return for an implicit result.'),
    1899: ('readonly-attribute', 'Attach the reviewed storage attribute to its own declaration.'),
    1902: ('file-policy', 'Respect existing feature tags, header, BOM and line endings.'),
    1949: ('block-inserts', 'Keep helper and prologue scope including single-statement bodies. Do not read an unused value.'),
    1985: ('case-inserts', 'Keep arm-local helpers inside the selected case.'),
    1991: ('splice', 'Preserve every unaffected token and ordered insertion at its boundary.'),
    1992: ('declaration-helpers', 'Attach only helpers belonging to this declaration or return the spliced result unchanged.'),
}

# Extra rules apply in addition to the branch list.
ADDITIONAL = {
    1285: ['program-odin'],
    1286: ['program-odin'],
    1287: ['emit-policy', 'eval-order'],
    1575: ['emit-assignment', 'tool-errors'],
    1581: ['emit-policy', 'eval-order'],
    1612: ['eval-exit'],
    1617: ['eval-order'],
    1652: ['emit-private'],
    1763: ['collection-set'],
    1828: ['emit-conversion', 'phase-policy'],
    1875: ['program-odin'],
    1881: ['eval-order', 'switch-result', 'number-big'],
    1895: ['fn-callback'],
    1902: ['emit-policy'],
    1991: ['program-odin', 'emit-private', 'names-location'],
}
# Each link names an existing semantic judgment rather than duplicating it for
# every profile. Apply all relevant axes, including mixed files in a package.
POLICIES = [
    ('language', 'thor native-odin migrated-odin', 'program-odin program-migration emit-policy', 'Determine the dialect and inherited rules per file. Never choose syntax by output extension.'),
    ('phase', 'required optional barrier override inactive', 'phase-policy phase-switch phase-cache', 'Preserve the selected evaluation phase, inactive alternatives, dependencies and mandatory diagnostics.'),
    ('fold', 'normal required aggressive override', 'phase-policy phase-run', 'Required work remains mandatory. Only override may cross a runtime barrier.'),
    ('assert-type', 'checked unchecked', 'emit-policy eval-trap', 'Preserve the local and inherited type-assertion policy independently of bounds and general assertions.'),
    ('bounds', 'inherited checked unchecked', 'eval-trap emit-policy', 'Use the effective check setting at the original operation, including local overrides. No unchecked safety claim.'),
    ('assertions', 'active disabled', 'eval-trap emit-policy', 'Preserve the source assertion policy. Compiler work cannot depend on an assertion executing.'),
    ('build', 'debug optimized', 'eval-order storage-clean', 'Optimization cannot change required effects, ownership or observable exits.'),
    ('purpose', 'type-query runtime helper', 'call-query emit-policy', 'Type evidence cannot silently become executable code. Helper effects are attributable to their source use.'),
    ('environment', 'host target', 'program-selection emit-sdk phase-run', 'Keep host execution separate from the target layout, SDK, selected declarations and reflection.'),
    ('instrumentation', 'ordinary tracked', 'emit-tracing', 'Install only the selected instrumentation and preserve the actual entry point.'),
    ('cache', 'cold reused', 'phase-cache', 'Recheck semantic dependencies and reproduce a fresh outcome, including rejection.'),
]

# A check on an input is distinct from proof that the input is correct.
ASSUMPTIONS = [
    ('scope', 'Classification and the pinned language references reflect the intended language.', 'Prove a cover of the normative grammar and a total disposition for every lowering case. Review any intended behavior changes separately.'),
    ('sdk', 'The pinned native syntax declarations and inherited Odin rules are authoritative.', 'Check declarations against the selected SDK and formalize each inherited operation or publish its external contract.'),
    ('compiler', 'Rust standard macros, derives and configuration follow the selected toolchain.', 'Check expanded programs for supported toolchains or validate all emitted artifacts independently, including helper bodies.'),
    ('input', 'Host file selection, physical paths, frontend trees and projections are faithful outside the independent reader.', 'Derive selected files, dependencies, tokens, types, permissions and binding identities from the original bytes on both sides.'),
    ('runtime', 'Library contracts, external effects and worker progress assumptions hold.', 'Prove each applicable implementation against its contract or keep a documented boundary.'),
    ('execution', 'The Lean kernel, native backend, operating system and hardware meet their contracts.', 'Keep these as named assumptions outside Thor-to-Odin translation correctness.'),
]
OPTIONS = [
    ('feature', 'dynamic-literals force-type-assert global-context integer-division-by-zero:all-bits integer-division-by-zero:self integer-division-by-zero:trap integer-division-by-zero:zero using-stmt',
     'emit-policy names-using eval-trap', 'Apply the selected native feature in its declared scope, including disabled features and division behavior.'),
    ('vet', 'atomic-access cast deprecated explicit-allocators nil-deref semicolon shadowing style tabs uninitialized unused unused-imports unused-procedures unused-variables using-param using-stmt when-shadowing',
     'emit-policy tool-errors', 'Retain applicable advice on the original declarations without treating a native option as a Thor ownership proof.'),
    ('vet-allocation', 'no_alloc', 'attr-no-alloc', 'Check the selected file contract and its reachable operations.'),
    ('analysis', 'atomic escape', 'emit-policy', 'Preserve the native analysis requests on the original operations.'),
]

# Source positions where the lexer, parser or exporter explicitly reads or
# sets the Thor dialect. Keep the meaning of an alternative independent of
# its current function and position. Lines with multiple roles carry both.
DIALECT = {
    'frontend/parser/precedence.odin': {9: 'expr-concat', 12: 'expr-power'},
    'frontend/main.odin': {521: 'program-selection', 558: 'program-migration'},
    'frontend/tokenizer/tokenizer.odin': {692: 'format-fields', 811: 'expr-power emit-assignment', 952: 'expr-concat'},
    'frontend/parser/thor_expressions.odin': {
        174: 'fn-tail', 348: 'format-fields', 359: 'format-fields', 365: 'format-fields'},
    'frontend/parser/local_plan.odin': {14: 'binding-immutable names-location'},
    'frontend/parser/parser.odin': {
        124: 'optional-panic tool-errors', 193: 'program-selection', 351: 'phase-switch',
        1045: 'loop-typed', 1058: 'expr-membership', 1066: 'loop-typed', 1148: 'switch-compare',
        1258: 'contract-check contract-guard', 1525: 'phase-switch', 1654: 'switch-skip names-location',
        1909: 'binding-slice', 2053: 'binding-slice',
        2125: 'call-site', 2492: 'fn-input fn-callback', 2504: 'collection-set', 2507: 'switch-result',
        2524: 'format-fields', 2535: 'optional-list', 2560: 'phase-run phase-policy',
        2636: 'switch-result switch-skip', 2764: 'expr-constraint', 2780: 'fn-tail',
        2852: 'collection-build', 2901: 'expr-array', 2916: 'expr-array', 3048: 'expr-constraint',
        3140: 'expr-constraint', 3430: 'collection-build', 3479: 'phase-policy program-migration',
        3485: 'phase-policy', 3487: 'phase-policy', 3490: 'phase-policy',
        3716: 'optional-panic', 3753: 'collection-set', 3767: 'expr-concat',
        3856: 'expr-power', 3886: 'expr-ternary', 3928: 'optional-list', 3940: 'expr-membership expr-interval',
        3987: 'scope-owner', 4138: 'binding-immutable',
        4144: 'binding-immutable tool-errors', 4149: 'switch-result number-big', 4224: 'names-import', 4250: 'names-import',
    },
}

# A released case retains its original identifier when its implementation
# moves. DIALECT and the case's forms always give the current source location.
DIALECT_IDENTITIES = {
    'frontend/tokenizer/tokenizer.odin': {692: 'tokenizer-672', 811: 'tokenizer-791', 952: 'tokenizer-932'},
    'frontend/main.odin': {
        521: 'main-526', 558: 'main-562',
    },
    'frontend/parser/parser.odin': {
        124: 'parser-123', 193: 'parser-192', 351: 'parser-344', 1045: 'parser-1013',
        1058: 'parser-1026', 1066: 'parser-1034', 1148: 'parser-1116', 1258: 'parser-1226',
        1525: 'parser-1530', 1654: 'parser-1659', 1909: 'parser-1914', 2053: 'parser-2058',
        2125: 'parser-2130', 2492: 'parser-2492', 2504: 'parser-2504', 2507: 'parser-2507',
        2524: 'parser-2524', 2535: 'parser-2535', 2560: 'parser-2560', 2636: 'parser-2636',
        2764: 'parser-2766', 2780: 'parser-2782', 2852: 'parser-2854', 2901: 'parser-2903',
        2916: 'parser-2918', 3048: 'parser-3050', 3140: 'parser-3142', 3430: 'parser-3432',
        3479: 'parser-3481', 3485: 'parser-3487', 3487: 'parser-3489', 3490: 'parser-3492',
        3716: 'parser-3714', 3753: 'parser-3751', 3767: 'parser-3765', 3856: 'parser-3853',
        3886: 'parser-3883', 3928: 'parser-3925', 3940: 'parser-3937', 3987: 'parser-3984',
        4138: 'parser-4133', 4144: 'parser-4140', 4149: 'parser-4147', 4224: 'parser-4222',
        4250: 'parser-4248',
    },
    'frontend/parser/thor_expressions.odin': {
        348: 'thor_expressions-357', 359: 'thor_expressions-368', 365: 'thor_expressions-374',
    },
    'frontend/parser/local_plan.odin': {
        14: 'parser-4138',
    },
}


def dialect_case(path, line):
    stem = path.rsplit('/', 1)[-1].removesuffix('.odin')
    return 'dialect/' + DIALECT_IDENTITIES.get(path, {}).get(line, f'{stem}-{line}')


SDK_NODES = """
Package File Comment_Group Bad_Expr Ident Implicit Undef Basic_Lit Basic_Directive Ellipsis
Proc_Lit Comp_Lit Tag_Expr Unary_Expr Binary_Expr Paren_Expr Selector_Expr
Implicit_Selector_Expr Selector_Call_Expr Index_Expr Deref_Expr Slice_Expr Matrix_Index_Expr
Call_Expr Field_Value Ternary_If_Expr Ternary_When_Expr Or_Else_Expr Or_Return_Expr
Or_Branch_Expr Type_Assertion Type_Cast Auto_Cast Proc_Group Typeid_Type Helper_Type
Distinct_Type Poly_Type Proc_Type Pointer_Type Multi_Pointer_Type Array_Type Dynamic_Array_Type
Fixed_Capacity_Dynamic_Array_Type Struct_Type Union_Type Enum_Type Bit_Set_Type Map_Type
Relative_Type Matrix_Type Bit_Field_Type Bad_Stmt Empty_Stmt Expr_Stmt Tag_Stmt Assign_Stmt
Block_Stmt If_Stmt When_Stmt Return_Stmt Defer_Stmt For_Stmt Range_Stmt
Case_Clause Switch_Stmt Type_Switch_Stmt Branch_Stmt Using_Stmt Bad_Decl Value_Decl Package_Decl
Import_Decl Foreign_Block_Decl Foreign_Import_Decl Attribute Field Field_List Bit_Field_Field
Asm_Template Asm_Spec Asm_Register Asm_Clobber Asm_Label Asm_Label_Decl Asm_Instruction
Asm_Memory_Operand Asm_Register_Group Asm_Directive
""".split()

SDK_TOKENS = """
Invalid EOF Comment File_Tag B_Literal_Begin Ident Integer Float Imag Rune String B_Literal_End
B_Operator_Begin Eq Not Hash At Dollar Pointer Question Add Sub Mul Quo Mod Mod_Mod And Or Xor
And_Not Shl Shr Cmp_And Cmp_Or Mul_Mul B_Assign_Op_Begin Add_Eq Sub_Eq Mul_Eq Quo_Eq Mod_Eq
Mod_Mod_Eq And_Eq Or_Eq Xor_Eq And_Not_Eq Shl_Eq Shr_Eq Cmp_And_Eq Cmp_Or_Eq B_Assign_Op_End
Increment Decrement Arrow_Right Undef B_Comparison_Begin Cmp_Eq Not_Eq Lt Gt Lt_Eq Gt_Eq
B_Comparison_End Open_Paren Close_Paren Open_Bracket Close_Bracket Open_Brace Close_Brace Colon
Semicolon Period Comma Ellipsis Range_Half Range_Full B_Operator_End B_Keyword_Begin Import
Foreign Package Typeid When Where If Else For Switch In Not_In Do Case Break Continue
Fallthrough Defer Return Proc Struct Union Enum Bit_Set Bit_Field Map Dynamic Auto_Cast Cast
Transmute Distinct Using Context Or_Else Or_Return Or_Break Or_Continue Asm Matrix B_Keyword_End
""".split()

def variants(first, last):
    return SDK_NODES[SDK_NODES.index(first):SDK_NODES.index(last)+1]


SDK_UNIONS = {
    'Any_Node': SDK_NODES,
    'Any_Expr': variants('Bad_Expr', 'Bit_Field_Type') + [
        'Asm_Template', 'Asm_Register', 'Asm_Label', 'Asm_Memory_Operand', 'Asm_Register_Group'],
    'Any_Stmt': variants('Bad_Stmt', 'Foreign_Import_Decl') + [
        'Asm_Spec', 'Asm_Clobber', 'Asm_Instruction', 'Asm_Label_Decl', 'Asm_Directive'],
}

# Only actual clauses belong here. A guard modifies clauses. Workers and
# shared handles have library contracts and do not introduce attributes.
CLAUSES = [
    ('read', '.read', 'contract-read', 'Read through the named input without modifying or retiring its storage.'),
    ('write', '.write', 'contract-write', 'Permit writes through live writable storage without consuming it.'),
    ('exclusive', '.exclusive', 'contract-exclusive', 'No other argument may overlap the allocation during the loan.'),
    ('consume', '.consume', 'contract-consume', 'Release the whole owner once, including owned rows before the table.'),
    ('take', '.take', 'contract-take', 'Transfer the caller’s authority over the whole allocation.'),
    ('owns', '.owns', 'contract-owns contract-take', 'Move the matching take into the designated caller storage under the same guard.'),
    ('drain', '.drain', 'contract-drain', 'Retire independently owned rows and keep the outer table live.'),
    ('view', '.return_view', 'contract-return-view', 'Limit each borrowed result to the declared origins and their live generations.'),
    ('owned', '.return_owned', 'contract-return-owned', 'Deliver an independent whole owner for each promised result.'),
]
EFFECTS = [
    ('guard', 'if-ok if-not-ok', 'contract-guard', 'Only the active outcome transfers ownership. Only take, consume and owns allow guards.'),
    ('worker', 'thor:workers thor:parallel', 'contract-worker basic-pmap', 'Preserve partitions and transferred owners until completion or failed submission.'),
    ('ticket', 'thor:shared', 'contract-shared', 'Distinguish copying a handle from acquiring a new ticket.'),
    ('generation', 'allocate release grow relocate reuse', 'storage-generation storage-access', 'A new allocation does not revive an expired view even at the same address.'),
    ('named', 'binding cleanup transfer', 'fn-named fn-result storage-clean', 'Discharge named owners on every normal exit. Distinguish anonymous scratch results.'),
    ('propagation', 'or_return', 'optional-return eval-choice', 'Propagate failure with the surrounding results and pending cleanup.'),
    ('evidence', 'record replay', 'emit-certificate', 'Bind the certificate to the selected inputs and actual output. Never trust a missing derivation.'),
    ('analysis', 'vet --unverified', 'vet-verdict', 'Report a verdict for the selected program. An exhausted search cannot certify it.'),
    ('editing', 'vet-apply', 'vet-edit', 'Preserve other configurations and all still-relevant declarations and uses.'),
    ('unclassified', 'Other', 'program-odin tool-errors', 'Recover a concrete reviewed form or decline evidence. An unknown node alone has no translation rule.'),
]

# Partition public entry points, aliases and internal support declarations.
LIBRARY = [
    ('parallel', 'pmap', 'basic-pmap contract-worker', 'Preserve job order in the result, including named multiple outputs.'),
    ('hash', 'hash try_hash Hash_Algorithm Hash_Error', 'basic-hash', 'Respect the selected algorithm, value representation and error path.'),
    ('graph', 'deepclone deepfree Deep_Error', 'basic-clone', 'Preserve sharing and cycles in supported clones and release each allocation once.'),
    ('set', 'to_set to_slice', 'collection-set basic-import', 'Allocate a shallow container and leave key storage with its existing owners.'),
    ('zip', 'zip', 'basic-zip', 'Borrow named columns and stop at the shortest input.'),
    ('print', 'print', 'basic-reduce format-helpers', 'Write arguments with the selected separator, ending and flush behavior.'),
    ('table', 'table', 'basic-reduce format-helpers', 'Return allocated formatted text, respecting column widths and number formatting.'),
    ('inspect', 'type size', 'basic-import call-query', 'Reflect the selected type or its size using the native parameter contract.'),
    ('swap', 'swap', 'basic-import emit-assignment', 'Exchange the two selected values using simultaneous assignment.'),
    ('arena', 'scoped_arena _destroy_scoped_arena _Scoped_Arena', 'basic-arena', 'Use the saved parent for teardown at scope exit.'),
    ('sort', 'sorted', 'basic-sort', 'Sort a new copy using the selected order.'),
    ('parse', '_parse_int _int _i64 _i32 _i16 _i8 _uint _u64 _u32 _u16 _u8 _i128 _f32 _f64 _bool',
     'basic-import emit-conversion', 'Keep destination width, numeric base where applicable and parse success.'),
    ('text', '_string join split', 'basic-import basic-reduce', 'Keep allocated text distinct from an allocated array of borrowed text views.'),
    ('io', 'input read write', 'basic-import', 'Preserve stream and file effects, results and error propagation.'),
    ('clone', 'clone', 'basic-import basic-reduce', 'Use the selected container copy and allocator, without assuming a deep graph clone.'),
    ('transform', 'fmap filter', 'basic-map', 'Apply the selected callback in order and preserve ownership of the result container.'),
    ('reduce', 'and or sum', 'basic-reduce', 'Evaluate arguments before the reduction, including for short-circuit scans.'),
    ('range', 'range range_end range_start_end range_start_end_step', 'basic-reduce', 'Create an end-exclusive progression in the direction of the stride. A zero stride produces an empty result.'),
    ('unicode', 'chr ord ord_string ord_rune ord_bytes', 'basic-reduce', 'Require a valid scalar for text and rune conversions or a single byte for the byte overload.'),
    ('random', 'random', 'basic-reduce call-site', 'Keep inclusive bounds and generator effects. Distinguish an omitted bound from an explicit zero.'),
]

# Generated fragment constructors and the two import resolvers. Dynamic
# native names require a separate entry for each source of candidate names.
RUST_CASES = {
    'invoke': MACROS, 'attribute': RUST_ATTRIBUTES, 'derive': DERIVES,
    'fragment': [
        ('source', 'source', 'names-location program-odin', 'Only unchanged input text may have an exact source origin.'),
        ('generated', 'generated', 'names-location emit-private', 'Attribute generated bytes to the originating span without marking them exact.'),
        ('compose', 'concat append finish', 'names-location eval-order', 'Preserve part order, ranges and offsets when flattening fragments.'),
        ('map', 'expansion annotated at_use region', 'names-location emit-tracing', 'Keep the intended definition or use span and nested regions.'),
        ('witness', 'witness', 'emit-certificate', 'Record the selected node and rule without changing the generated text.'),
    ],
    'emit': [
        ('copy', 'copy Code::source', 'names-location program-odin', 'Copy the selected bytes and preserve their exact origin.'),
        ('insert', 'g gen Code::generated', 'names-location emit-private', 'Record the source and insertion point for synthesized text.'),
        ('call', 'helper_call', 'call-site emit-private eval-order', 'Bind the intended helper and retain the required evaluation order.'),
        ('combine', 'splice Code::concat', 'eval-order names-location', 'Retain untouched gaps during replacement. Concatenate parts in the required order.'),
        ('map', 'region expansion at_use annotated', 'names-location emit-tracing', 'Carry source and debug associations through the enclosing operation.'),
        ('witness', 'witness', 'emit-certificate', 'Attach evidence only at the selected site and preserve its bytes.'),
    ],
    'module': [
        ('big', 'big', 'number-big storage-clean', 'Select the big-number operation and preserve scratch versus transferred results.'),
        ('numeric', 'numeric', 'expr-power expr-extrema number-big', 'Preserve numeric type, promotion and operator selection.'),
        ('set', 'sets', 'collection-set', 'Keep mutations distinct from operations on fresh tables.'),
        ('comprehension', 'comprehension', 'collection-build', 'Keep allocation, iteration and filtering order and result ownership.'),
        ('sequence', 'sequence', 'loop-typed index-sequence index-view', 'Preserve widths, negative indexing, bounds policy and view identity.'),
        ('pure', 'pure', 'fn-input fn-callback fn-result', 'Preserve checked entry, callback and result obligations.'),
        ('optional', 'optional', 'optional-panic optional-list optional-return', 'Select the failure path only when required by the optional result.'),
        ('eval', 'eval', 'phase-run phase-policy', 'Preserve the selected compile-time action and reconstruction.'),
        ('scope', 'scoped', 'scope-owner storage-clean', 'Tie cleanup to the correct activation and exit.'),
        ('format', 'format', 'format-fields format-helpers', 'Preserve the selected field conversion and formatting options.'),
        ('temporary', 'temporaries', 'format-life storage-clean', 'Release captured temporary strings after the last required observation.'),
    ],
    'native': [
        ('type', 'bool i128 i32 int string u128 rust/src/contextlower.rs#context_type rust/src/resultlower.rs#return_query_witness', 'program-odin emit-private', 'Resolve the intended native type without capture by user declarations.'),
        ('query', 'align_of offset_of size_of type_of typeid_of', 'call-query emit-private', 'Preserve native layout or type queries without evaluating a type-only operand.'),
        ('pack', 'compress_values expand_values', 'program-odin eval-order', 'Keep the native component order, type and evaluation count.'),
        ('zip', 'soa_zip', 'program-odin eval-order basic-zip call-type', 'Evaluate named columns once in source order. Bind by field name and construct the native view in declaration order.'),
        ('value', 'len max delete', 'program-odin storage-clean', 'Select the native operation and its original value and lifetime effects.'),
        ('location', 'rust/src/branchlocations.rs#branch_location', 'names-location emit-private', 'Qualify primitives used by generated branch-location helpers.'),
        ('panic', 'rust/src/switches.rs#native_switch', 'switch-result eval-trap', 'Choose the context-compatible panic for an unmatched switch.'),
    ],
}

# Context matters more than the token alone. Resolve these alternatives
# after selecting the language of the file and before choosing a helper.
OPERATORS = {
    'optional': ('or_else', 'Only a failed status selects the fallback.'),
    'condition': ('? if', 'Evaluate the condition, then only the selected result.'),
    'static': ('when', 'Resolve the static branch under the active configuration.'),
    'exclusive-end': ('.. ..<', 'Exclude the upper endpoint. Distinguish an interval from spread or a slice.'),
    'inclusive-end': ('..=', 'Include the upper endpoint without incrementing it.'),
    'lazy': ('|| &&', 'Skip the right operand when the left decides the Boolean.'),
    'equality': ('== !=', 'Use equality for the resolved operands, including logical set contents.'),
    'order': ('< <= > >=', 'Keep ordered comparison and any required numeric promotion.'),
    'membership': ('in not_in', 'Separate constraints, intervals and container lookup. Negate only the final decision.'),
    'concat': ('++', 'Associate left at additive precedence and require compatible constant sequences.'),
    'power': ('**', 'Associate right above unary signs. Prefix expansion is a different operation.'),
    'product': ('*', 'Separate constant string repetition from record and scalar multiplication.'),
    'difference': ('-', 'Distinguish set difference from subtraction and prefix negation.'),
    'arithmetic': ('+ / %', 'Preserve the selected component-wise or numeric operation, including its failure policy.'),
    'set-or-bitwise': ('| & ~', 'Disambiguate set union, intersection and symmetric difference from native bit operations.'),
    'native': ('%% &~ << >>', 'Keep native modulo, bit clear and shift behavior, including widths and preconditions.'),
}
FLAGS = {
    'PureFunction': 'Check the pure body and each return, even when the emitted signature says proc.',
    'PureFunctionType': 'Apply purity constraints to all selected targets, including indirect calls.',
    'ImplicitReturn': 'Return the final value once. Do not reinterpret a non-value statement as a result.',
    'MatrixRowMajor': 'Retain the explicit native row-major layout.',
    'MatrixColumnMajor': 'Retain the explicit native column-major layout.',
}
ROLES = {
    'group': 'Preserve delimiters, list boundaries and statement separation.',
    'prefix': 'Resolve sign, complement, address formation, pointer type or logical negation in the original context.',
    'suffix': 'Dereference the selected pointer once.',
    'unsupported-step': 'Reject decrement in either position.',
    'undefined': 'Preserve native undefined initialization.',
    'member': 'Preserve selection, receiver or result signature according to the enclosing syntax.',
    'declaration': 'Separate constants, variables, immutable bindings, defaults and cleanup markers.',
    'directive': 'Classify the exact attribute, directive or polymorphic name before interpreting its operands.',
    'write': 'Capture each destination once. Preserve compound operations and the order of stores.',
    'expand': 'Use native prefix expansion, preserving component order.',
}
