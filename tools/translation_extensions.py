"""Core 4. Trace a rule or case to its operation, theorem and exact limit.

These are review links. They never populate a rule's proof or replay claims.
"""
if __package__:
    from . import translation_boundary as boundary
else:
    import translation_boundary as boundary

DOC = boundary.BASE/'translation-extensions.md'
MARKER = '<!-- Core 4 operation inventory -->'
require = boundary.require

# Each entry gives a reviewed projection. A core rule can have a separate
# fragment proof without being representable inside the combined language.
ROUTES = (
    ('program-odin', 'typed', 'Region.native', 'ThorExtension.correct',
     'Identity on admissible Odin instructions, not arbitrary Odin text or ABI extensions.'),
    ('names-location call-site', 'typed', 'Site and Key', 'ThorTyped.execution',
     'Preserve supplied file and byte spans on events and stops. Caller text, columns and paths come from the reader.'),
    ('eval-order emit-assignment', 'typed', 'Flow.assign and set', 'ThorTyped.Batch.once ThorTyped.Batch.visible',
     'Word stores, captured places, left-to-right effects and overlapping writes. No arbitrary aggregate destructuring.'),
    ('eval-choice expr-ternary', 'typed', 'choose and branch', 'ThorTyped.execution ThorTyped.Flow.step',
     'Typed guards and one chosen arm, including an early exit.'),
    ('eval-exit', 'typed', 'jump, loop and returnVal', 'ThorTyped.Flow.everyJoin ThorTyped.Flow.divergence',
     'Labeled transfers and one scalar result or unit per call.'),
    ('eval-defer', 'typed', 'deferAt and protect', 'ThorTyped.Flow.unwind',
     'Nested confined cleanups, with a snapshot before unwinding.'),
    ('eval-trap', 'typed', 'check and panicAt', 'ThorTyped.Flow.step ThorTyped.execution',
     'Bounds, elidable assertions and unconditional stops. No process or message formatting model.'),
    ('storage-generation', 'typed', 'create and append', 'ThorTyped.Storage.growth ThorTyped.Storage.noPartialGrowth',
     'Logical word buffers and a common allocation policy. Physical allocator implementation is external.'),
    ('storage-access binding-slice', 'typed', 'borrow and pin', 'ThorTyped.Storage.same ThorTyped.Flow.checked',
     'View identity, bounds and writable permission. Transitive permission inference precedes this model.'),
    ('storage-clean scope-owner', 'typed', 'withOwner, give and release', 'ThorExtension.joins ThorTyped.Storage.taken',
     'One logical slot per binding, conditional release on unwind and explicit whole-owner moves.'),
    ('binding-immutable attr-unused', 'gate', 'immutable and unused', 'ThorExtension.decision ThorExtension.rejected',
     'Resolved write or qualifying-use lists, including specialization identity. Completeness of those lists is assumed.'),
    ('expr-array expr-concat expr-repeat', 'typed', 'operate on array, concat and repeatBytes', 'ThorExtension.helper ThorExpr.sameOp',
     'Captured ordered word lists and natural repetition counts. Shape and element types are resolved.'),
    ('expr-membership expr-extrema', 'typed', 'operate on member and extreme', 'ThorExtension.helper ThorExpr.empty_spread',
     'Integer equality and extrema, including the empty spread status.'),
    ('expr-interval', 'typed', 'interval', 'ThorTyped.ranges ThorTyped.execution',
     'Signed word comparisons with resolved open or closed endpoints and inversion.'),
    ('expr-constraint', 'gate', 'oneOf and Instance.valid', 'ThorExtension.decision ThorDispatch.determined',
     'Canonical closed types. Constant expressions and value-list inference are outside the gate.'),
    ('expr-power', 'typed', 'operate on pow', 'ThorExtension.helper ThorExpr.power',
     'Captured word base, integral exponent and a trap on negative powers.'),
    ('expr-struct', 'typed', 'fields or operate on record', 'ThorExtension.fieldValues ThorFields.fields',
     'Flat non-padding integer fields with supplied field layouts.'),
    ('loop-typed', 'gate', 'loopIndex and loop', 'ThorHelpers.loop_type ThorTyped.Flow.mapLoop',
     'Nonnegative fixed index domain before narrowing. Separate visited-index proof for dynamic iteration.'),
    ('index-sequence index-view', 'typed', 'fixed, index and slice', 'ThorTyped.indexOp ThorTyped.sectionOp',
     'Core 2 word places and subviews with the effective indexing policy.'),
    ('format-fields format-helpers format-life', 'typed', 'format and withOwner', 'ThorExtension.helper ThorHelpers.format ThorTyped.Flow.unwind',
     'Byte chunks in capture order and scoped release. Verbs, rendering and native builder capacity are separate.'),
    ('collection-build basic-map', 'typed', 'select and transform', 'ThorExtension.filter_order ThorCollections.map_order',
     'Word map, affine callback and half-open predicate. Captured input, no effectful predicate or deep copy.'),
    ('collection-set', 'typed', 'contains', 'ThorExtension.helper ThorSets.set_operation',
     'Integer set membership after construction and algebra. No table layout or iteration order.'),
    ('switch-result switch-compare switch-skip', 'typed', 'selection, branch and skip', 'ThorTyped.switches ThorTyped.Flow.step',
     'First matching word alternative and fallback, branch to a no-op for a skipped store. Exhaustiveness is resolved.'),
    ('optional-panic', 'typed', 'orPanic', 'ThorExtension.bridge ThorTyped.Flow.step',
     'One Boolean status and a mandatory panic at its site. No rich error payload or host exception.'),
    ('optional-list optional-return', 'typed', 'fallback with assign or tail', 'ThorExtension.bridge ThorTyped.Flow.unwind',
     'One resolved success condition, lazy result stores and a single early return. Tuple ABI is external.'),
    ('call-default call-type fn-specialize', 'typed', 'dispatch and invoke', 'ThorExtension.unique ThorExtension.callback ThorDispatch.determined',
     'Closed unary word specializations, unique viable candidate and optional default callback. No recursive inference.'),
    ('call-query', 'fragment', 'type-only witness and result packing', 'ThorDispatch.query_exact ThorDispatch.packed',
     'Separately resolved signatures. Runtime invocation does not recompute a type query.'),
    ('fn-input fn-named fn-result', 'gate', 'checkedFn and explicit storage', 'ThorExtension.checkedBody VetFn.safe_for_all_callers',
     'Normalized branch, projection and owner paths. The model does not derive effects or name obligations from the body.'),
    ('fn-tail', 'typed', 'tail and snapshot', 'ThorTyped.Flow.coverage ThorExtension.coverage',
     'One typed value or abrupt termination. Structural checks can reject a path that never falls through.'),
    ('fn-callback', 'typed', 'callback with resolved key', 'ThorExtension.callback ThorExtension.unique',
     'Known non-null unary word target or omitted argument with fallback. Purity is a separate judgment.'),
    ('phase-run phase-policy', 'typed', 'compute and stage', 'ThorExtension.policyExact ThorExtension.staged ThorExtension.noRetry',
     'Closed natural selection or captured scalar helper in all four modes. No retry after a selected trap. Host execution is separate.'),
    ('phase-switch', 'typed', 'whenEq', 'ThorExtension.bridge ThorExtension.exactDiagnostics',
     'Resolved natural equality, including suppression of inactive static checks.'),
    ('contract-check contract-read contract-write contract-exclusive', 'gate', 'contract on resolved paths',
     'ThorExtension.decision ThorStatic.decision ThorStatic.at_call',
     'Complete finite paths, declared modes, guards and caller frame supplied by the reader.'),
    ('contract-consume contract-take contract-owns contract-drain contract-guard', 'gate', 'contract on transfer paths',
     'ThorStatic.decision ThorStatic.preserved ThorStatic.drained',
     'Normalized handoff, guarded disposition and distinct drain slots. No inference of arbitrary container invariants.'),
    ('contract-return-view contract-return-owned', 'gate', 'contract on result paths', 'ThorStatic.decision ThorStatic.at_call',
     'Resolved owner and view origins on enumerated exits.'),
    ('contract-worker contract-shared', 'gate', 'contract on tasks and tickets', 'ThorStatic.decision ThorChecks.closed',
     'Resolved task and shared-ticket events, not general concurrent execution.'),
    ('attr-no-alloc', 'gate', 'noAlloc', 'ThorChecks.allocation_free ThorExtension.decision',
     'Closed may-execute graph under the effective assertion policy. Required calls cannot be elided.'),
    ('number-big', 'typed', 'exact and scalarResult', 'ThorExtension.helper ThorNumeric.folded',
     'Closed exact natural computations projected to a representable result. No general bignum runtime or floating conversion.'),
    ('tool-errors', 'gate', 'diagnose', 'ThorExtension.exactDiagnostics ThorExtension.rejected',
     'Category and original site of active gates only. No wording, editor transport or diagnostic for every rejection.'),
    ('basic-pmap', 'typed', 'parallel', 'ThorExtension.complete ThorExtension.schedules',
     'Pure word rows. All complete modeled schedules, task failure, serial fallback and output order.'),
    ('basic-sort', 'typed', 'sorted', 'ThorExtension.ordered',
     'Default ascending integer copy, permutation and pairwise order. No custom comparator or stability premise.'),
    ('basic-zip', 'typed', 'zipCount', 'ThorExtension.helper ThorCollections.zip',
     'Length and indexed observation of two columns. Native view construction and lifetime remain separate.'),
    ('basic-reduce', 'typed', 'reduce', 'ThorExtension.reduced ThorCollections.short',
     'Left reduction with word addition. Other helpers have separate contracts.'),
    ('basic-arena', 'fragment', 'destroy', 'ThorCollections.scoped_arena',
     'Membership of surviving arena entries, outside the word heap.'),
    ('basic-clone', 'fragment', 'cloned', 'ThorCollections.topology ThorCollections.alias',
     'Sharing and finite paths through a relocated graph. Fresh storage and destruction require a separate argument.'),
    ('basic-hash', 'fragment', 'digest', 'ThorExtension.hashed',
     'Chunking of the FNV-1a byte fold. Input schema, cycles and XXH are external.'),
    ('emit-readonly', 'fragment', 'promotion', 'ThorOrigins.promotion',
     'Promotion eligibility in the origin model. No change to ordinary views.'),
    ('emit-conversion', 'fragment', 'numeric conversion', 'ThorValues.conversion',
     'Resolved numeric witnesses only, outside the word-only invocation.'),
    ('emit-private', 'typed', 'Key and call frame', 'ThorTyped.Flow.mapEntry ThorTyped.Flow.mapReturn',
     'Preserve resolved declaration identity and restore caller bindings. Fresh names are supplied.'),
    ('emit-policy', 'gate', 'effective policy and noAlloc', 'ThorChecks.inherited ThorStatic.policies',
     'One effective configuration per typed region, with inheritance checked separately.'),
    ('emit-tracing', 'fragment', 'tracking hooks', 'ThorTrace.off ThorTrace.once',
     'Entry and hook selection in the separate instrumentation model.'),
    ('basic-import', 'fragment', 'helper qualification', 'ThorLibrary.unique ThorLibrary.resolved_call',
     'A resolved import list and supported call pieces. No inference of the full library namespace.'),
    ('program-selection names-scope names-import names-using', 'input', 'resolved interface, keys and slots', '',
     'Assume complete selection, provenance, names and promoted field resolution.'),
    ('phase-cache emit-resources emit-sdk emit-certificate', 'delivery', 'build history, resources and evidence', '',
     'Outside the typed computation. Separate cache, resource, SDK and certificate obligations apply.'),
    ('program-migration attr-ignore vet-verdict vet-edit', 'companion', 'migration and advice', '',
     'Independent command or advice rules. No runtime operation or static exemption.'),
)

# A parser spelling or renderer site is never itself a typed instruction.
# Its edges identify the projections to inspect once the site is decoded.
LAYER = {
    'reader': 'syntax spelling dialect annotation attribute role flag options boundary',
    'production': 'render edit emit fragment invoke derive',
    'semantics': 'operator native policy clause effect basic module',
}
EXCEPTIONS = {
    'foreign-or-native': 'syntax/unsafe flag/MatrixRowMajor flag/MatrixColumnMajor operator/native',
    'library-contract': ('basic/print basic/table basic/inspect basic/parse basic/text basic/io '
                         'basic/clone basic/range basic/unicode basic/random'),
    'unsupported': 'spelling/unsupported-step spelling/undefined role/unsupported-step role/undefined',
    'companion': 'effect/analysis effect/editing options/vet options/analysis',
}


# Concrete replay is limited to these operations in the documented grammar.
# No entire rule or corpus case is certified by assembly of individual links.
PRODUCTION = {
    'program-odin': 'one unchanged native result check',
    'names-location': 'read and bound spans, generated helper location',
    'eval-order': 'ordered calls, stores and final read',
    'emit-assignment': 'one slice element per word store',
    'eval-exit': 'one explicit word result per procedure',
    'eval-defer': 'generated cleanup after snapshot',
    'storage-access': 'one live writable word slice',
    'storage-clean': 'one scoped slot with its original allocator',
    'scope-owner': 'one zeroed machine-int slice',
    'binding-immutable': 'one fixed callback binding',
    'index-sequence': 'in-range literal word indices including from-end reads',
    'phase-run': 'forced closed unary word call',
    'phase-policy': 'normal mode, explicit vs runtime proc',
    'names-scope': 'distinct local names and closed unary declarations',
    'phase-cache': 'recheck delivered bytes regardless of hit history',
    'emit-private': 'first unused prefix, owner slot and helper capture',
    'emit-certificate': 'all v1 controls, source and output inventory',
}


def attach(report, contracts=None, routes=ROUTES):
    if contracts is None:
        contracts = boundary.load(boundary.CASES)['contracts']
    rules = report['rules']
    result = {}
    for names, kind, operation, names_of_proofs, limit in routes:
        proofs = names_of_proofs.split()
        require(kind in {'typed','gate','fragment','delivery','input','companion'}
                and operation.strip() and limit.strip() and names.split(), f'invalid projection for {names}')
        require(bool(proofs) == (kind in {'typed','gate','fragment'}), f'missing or spurious proof for {names}')
        for proof in proofs:
            require(proof in report['theorems'] and not report['theorems'][proof]['private'],
                    f'unknown extension theorem {proof}')
        for key in names.split():
            require(key in rules and key not in result, f'unexpected or repeated projection for {key}')
            role = rules[key]['boundary']['role']
            if kind in {'delivery','companion','input'} or role in {'delivery','companion'}:
                require(role == kind, f'wrong boundary for {key}')
            result[key] = dict(kind=kind, operation=operation, theorems=proofs, limit=limit)
    require(set(result) == set(rules), f'missing extension rules {sorted(set(rules)-set(result))}')
    layers = boundary.partition('extension case layers', {k:v.split() for k,v in LAYER.items()},
                                {name.partition('/')[0] for name in contracts})
    restrictions = dict(report['boundary']['restrictions'])
    for kind, names in EXCEPTIONS.items():
        for name in names.split():
            require(name in contracts and name not in restrictions, f'unexpected case exception {name}')
            restrictions[name] = kind
    require(set(restrictions) <= set(contracts), 'missing restricted case')
    edges = {(case,key) for key,row in rules.items() for case in row['boundary']['cases']}
    cases = {}
    for name, case in contracts.items():
        prefix = name.split('/')[0]
        require(len(case['obligations']) == len(set(case['obligations'])),
                f'duplicate case obligation {name}')
        require(case['rules'] and set(case['rules']) == {o.partition('/')[0] for o in case['obligations']},
                f'incomplete case {name}')
        projections = {}
        for key in case['rules']:
            require((name,key) in edges, f'unknown or repeated edge {name} → {key}')
            edges.remove((name,key))
            obligations = [o for o in case['obligations'] if o.startswith(key+'/')]
            require(all(o.partition('/')[2] in rules[key]['obligations'] for o in obligations),
                    f'unknown obligation for {name}')
            projections[key] = dict(operation=result[key]['operation'], obligations=obligations)
        cases[name] = dict(layer=layers[prefix], restriction=restrictions.get(name),
                           meaning=case['meaning'], projections=projections)
    require(not edges and len(cases) == report['boundary']['case_count'], 'missing extension cases')
    require(set(PRODUCTION) <= set(result) and all(PRODUCTION.values()), 'unknown production projection')
    for name in ('sound', 'exactReplay', 'gates', 'firstUnused', 'unique_delivery'):
        require('ThorProduction.'+name in report['theorems'], f'missing production theorem {name}')
    for key, row in rules.items():
        row['extensions'] = result[key]
        row['typed_replay'] = PRODUCTION.get(key)
    report['extensions'] = dict(schema=1, cases=cases)


def render(report, template):
    require(template.count(MARKER) == 1, 'missing or repeated operation inventory marker')
    rules = report['rules']
    cases = report['extensions']['cases']
    lines = [template.split(MARKER)[0].rstrip(), '', MARKER, '', '## Operation inventory', '',
             f"{len(rules)} rules, {len(cases)} cases, {sum(len(c['projections']) for c in cases.values())} rule-to-case links.",
             'The links describe where to check a rule. They confer no additional production proof credit.', '',
             '| Rule | Scope | Operation | Reviewed results | Limit |', '| --- | --- | --- | --- | --- |']
    for name, row in rules.items():
        route = row['extensions']
        links = []
        for theorem in route['theorems']:
            ref = report['theorems'][theorem]
            links.append(f"[`{theorem}`](../../{ref['file']}#L{ref['line']})")
        lines.append(f"| [`{name}`](../language-rules.md#{name}) | {route['kind']} | {route['operation']} "
                     f"| {', '.join(links) or '—'} | {route['limit']} |")
    lines += ['', '## Typed production replay', '',
              'These fragments apply only inside the [Core 5 grammar](translation-production.md).',
              'All other rules lack a concrete Core 5 reader. No whole case gains proof credit.',
              '', '| Rule | Checked fragment |', '| --- | --- |']
    lines.extend(f'| `{k}` | {v} |' for k, v in PRODUCTION.items())
    lines += ['', '## Case inventory', '', 'Use each listed rule’s operation and limit above together with',
              'the [case contract](translation-cases.json). A restriction takes precedence over all links.',
              '', '| Case | Layer | Restriction | Applicable rules |', '| --- | --- | --- | --- |']
    for name, row in cases.items():
        refs = ', '.join(f'`{key}`' for key in row['projections'])
        lines.append(f"| `{name}` | {row['layer']} | {row['restriction'] or '—'} | {refs} |")
    return '\n'.join(lines)+'\n'
