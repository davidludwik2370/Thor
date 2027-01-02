"""8.13B13. Compare scoped claims with B0, without promoting an obligation.

The review below is deliberate. Neither a shared vocabulary, a dependency
edge nor two proofs with different inputs imply a composition theorem.
The ordinary inventory validates the review. check_vet_proof independently
checks its theorem references against the elaborated decisions.
"""
from collections import Counter

if __package__:
    from . import translation_boundary as boundary
else:
    import translation_boundary as boundary

require = boundary.require
DOC = boundary.BASE / 'translation-post.md'
ROOT = 'ThorParsedTotal.composition'
BRANCHES = {'project': 'ThorParsedTotal.decision',
            'helper': 'ThorParsedTotal.Payload.decision', 'scalar': 'ThorParsedFast.decision'}

# Check each use at its own entry point. Referencing a helper somewhere
# in B12, or in a type instead of a proof, cannot discharge a C1 edge.
NATIVE = 'ThorC15Driver.fromRequest'
SCANNER = 'ThorC1ScanBoundary.fromRequest'
PREFIX = {
    SCANNER: {NATIVE, 'ThorC1ScanBoundary.file', 'ThorC1ScanBoundary.requiresMode',
              'ThorC1ScanBoundary.scannerLaws', 'ThorC1ScanBoundary.Physical.agreement'},
    'ThorC1ScanBoundary.Physical.agreement': {'ThorC1ScanBoundary.Physical.discovery',
        'ThorC1ScanBoundary.Physical.parsing', 'ThorC1ScanBoundary.Physical.origin',
        'ThorC1ScanBoundary.Physical.resumed', 'ThorC1ScanBoundary.Physical.details',
        'ThorC1ScanBoundary.Surface.location', 'ThorFrontGrammar.fileOffset',
        'ThorFrontGrammar.fileSpan', 'ThorFrontGrammar.fileHeadersExact',
        'ThorFrontLex.initialWithin', 'ThorFrontLex.prefixBound'},
    'ThorC1ScanBoundary.scannerLaws': {'ThorC1ScanBoundary.Prologue.requiresEvents',
        'ThorC1ScanBoundary.Prologue.original', 'ThorC1ScanBoundary.Prologue.decoded',
        'ThorC1ScanBoundary.Prologue.kept', 'ThorC1ScanBoundary.Prologue.bounds',
        'ThorC1ScanBoundary.Prologue.limited', 'ThorC1ScanBoundary.Surface.increment',
        'ThorC1ScanBoundary.Surface.rejects', 'ThorC1ScanBoundary.Surface.diagnostics',
        'ThorC1ScanBoundary.Surface.adjacent'},
    'ThorC1ScanBoundary.requiresMode': {'ThorC1ScanBoundary.decoded', 'ThorC1Leading.decoded',
        'ThorC15Scan.step'},
    'ThorC1ScanBoundary.file': {'ThorC1ScanBoundary.same', 'ThorC1ScanBoundary.entry',
        'ThorC1ScanBoundary.prefixScan', 'ThorC1Leading.scanned',
        'ThorC1Files.scanner', 'ThorC1Files.splitReader', 'ThorC1Leading.initialized',
        'ThorC1Leading.initial', 'ThorC1Leading.bom', 'ThorC1Leading.continued',
        'ThorC1Leading.decoded', 'ThorC1Leading.comment', 'ThorC1Leading.lineHigh',
        'ThorC1Comments.block', 'ThorC1Comments.decoded', 'ThorC1Comments.headTest',
        'ThorC1Comments.asciiTest', 'ThorC1Comments.wide', 'ThorC1Comments.skipHigh',
        'ThorC1Position.position', 'ThorC1Position.decoded', 'ThorC1Position.stable',
        'ThorC1Position.counted', 'ThorC1Position.prefixWalk', 'ThorC1Position.noBreaks',
        'ThorC15Cursor.fromBytes'},
}
FRONTEND = {
    **PREFIX,
    NATIVE: {'ThorC1Driver.fromRequest', 'ThorC15Driver.linked', 'ThorC15Driver.decisions'},
    'ThorC15Driver.linked': {
        'ThorC1Bindings.checked', 'ThorC15Driver.indexed', 'ThorC15Driver.chooseAt',
        'ThorC15Scope.overlays', 'ThorC15Scope.decoded', 'ThorC15Scope.one',
        'ThorC15Index.decoded', 'ThorC15Index.vectors', 'ThorC15Index.iterate',
        'ThorC15Index.root', 'ThorC15Scope.scopeAt', 'ThorC15Index.bound',
        'ThorC15Index.iteration', 'ThorFrontFrames.compressed', 'ThorC15Bind.hit',
        'ThorC15Bind.selection', 'ThorC15Bind.resolved', 'ThorC15Bind.fallback',
        'ThorC15Bind.agrees', 'ThorC15Bind.decoded', 'ThorC15Lookup.lookupExact',
        'ThorC15Lookup.traverse', 'ThorC15Lookup.scopeResult', 'ThorC15Lookup.timing',
        'ThorC15Lookup.same', 'ThorC15Lookup.decoded', 'ThorC15Lookup.passExact',
        'ThorC15Lookup.grandExact', 'ThorC15Lookup.headerEq', 'ThorC15Lookup.passHeader', 'ThorC15Lookup.placement',
        'ThorC15Lookup.direct', 'ThorC15Lookup.pointwise'},
    'ThorC15Driver.decisions': {
        'ThorC15Read.first', 'ThorC15Parse.decoded', 'ThorC15Scan.decoded',
        'ThorC15Parse.execute', 'ThorC15Parse.ranked', 'ThorC15Parse.chosen',
        'ThorC15Driver.normalOperator', 'ThorFrontParse.nativeStep',
        'ThorC15Parse.operator', 'ThorC15Parse.sameGuard', 'ThorC15Scan.keyword',
        'ThorC15Scan.step', 'ThorC15Scan.trace', 'ThorC15Digits.correspondence',
        'ThorC15Escape.decoded', 'ThorC15Escape.hexDigit', 'ThorC15Digits.loop',
        'ThorC15Cursor.correspondence', 'ThorC15Cursor.peekAt', 'ThorC15Cursor.observations',
        'ThorC15Cursor.emits', 'ThorC15Cursor.ordered', 'ThorC15Cursor.decoded',
        'ThorC15Cursor.byteBounds', 'ThorC15Cursor.bounds', 'ThorC15Cursor.distanceExact',
        'ThorC15Cursor.replayExact', 'ThorC15Cursor.fromBytes',
        'ThorC15Cursor.recovered', 'ThorC15Cursor.exactlyOne',
        'ThorC15Digits.bodyExact', 'ThorC15Digits.unitsExact', 'ThorC15Digits.firstError',
        'ThorC15Digits.fits', 'ThorC15Digits.checked', 'ThorC15Digits.exactWidth', 'ThorC15Digits.exactWidthIn',
        'ThorC15Bind.installed', 'ThorC15Bind.execute', 'ThorC15Bind.decoded'},
    'ThorC1Driver.fromRequest': {
        'ThorC1Input.physical', 'ThorC1Input.effective', 'ThorC1Input.condition',
        'ThorC1Input.exact', 'ThorShipInput.membership', 'ThorShipInput.listing',
        'ThorC1Input.target', 'ThorC1Input.exhaustive',
        'ThorC1Input.provenance', 'ThorC1Input.spelling',
        'ThorC1Driver.composition'},
    'ThorC1Driver.composition': {
        ROOT, 'ThorC1Bindings.checked', 'ThorC1Bindings.extracted',
        'ThorC1Bindings.refused', 'ThorC1Bindings.firstProblem',
        'ThorC1Bindings.unique', 'ThorParsedDelivery.rejected',
        'ThorC1Driver.observed', 'ThorC1Driver.delivered', 'ThorParsedBehavior.project'},
    'ThorC1Driver.observed': {
        'ThorC1Driver.delivered', 'ThorParsedLift.keeps', 'ThorC1Bindings.graph',
        'ThorParsedTargets.origin', 'ThorSemanticCalls.observer', 'ThorParsedGraph.exact',
        'ThorC1Bindings.schedule', 'ThorFrontHistory.symbols', 'ThorFrontHistory.reachable'},
    'ThorC1Bindings.checked': {
        'ThorC1Bindings.source', 'ThorC1Bindings.queries', 'ThorFrontGraph.origin',
        'ThorFrontOrigin.resolvedSlot', 'ThorC1Files.correspondence', 'ThorC1Files.lexed',
        'ThorC1Files.syntaxOf', 'ThorC1Files.scanner', 'ThorFrontGrammar.scanExact',
        'ThorOccurrenceReceipt.indexed', 'ThorOccurrenceReceipt.occurrence',
        'ThorC1Files.selection', 'ThorFrontOrigin.sharedTokens', 'ThorFrontGrammar.selectionExact',
        'ThorC1Files.normalized', 'ThorFrontFrames.compressed', 'ThorSyntaxPacket.both',
        'ThorFrontRoles.first', 'ThorFrontRoles.fallback'},
}

# Primary evidence per requirement. A separate lemma does not contribute
# its conclusion to any decision. An empty anchor explicitly records a gap.
# The C steps are necessary follow-up work, never evidence for B.
REVIEW = {
    'intent.behavior': ('project', 'ThorParsedBehavior.project', 'C6 C7',
        'One parameterless entry, matched interface and histories in every modeled world.',
        'General source validity, full ABI, arbitrary callers and availability.'),
    'binding.names': ('project', 'ThorParsedGraph.body', 'C1',
        'Reachable base bodies resolve to enabled file slots with recovered syntax.',
        'All name uses, generated captures and native visibility.'),
    'binding.calls': ('project', 'ThorParsedTypes.choice', 'C1 C2',
        'Unique best candidate and reached child of each recorded direct use in the base graph.',
        'Completeness of use extraction, full defaults and overload selection in Rust.'),
    'binding.callbacks': ('project', 'ThorParsedClosed.reaches', 'C1 C2',
        'Reported origins on normal or completed flow paths satisfy the closed origin check.',
        'Unknown or cyclic formal origins, escaping captures and caller metadata.'),
    'types.layout': ('separate', 'ThorParsedFrame.field', 'C1 C2',
        'Successful field packing bounds cell and byte offsets.',
        'Connect every runtime slot to byte layout, reflection and the target ABI.'),
    'types.values': ('project', 'ThorParsedTypes.results ThorParsedTypes.defaults', 'C1 C2',
        'Result instantiation and constant default evaluation in the reached base graph.',
        'General contextual conversions, distinct types and value constraints.'),
    'types.storage': ('separate', 'ThorParsedHeap.subview ThorParsedHeap.replaced', 'C2 C3',
        'Logical view bounds and replacement generations under slot preconditions.',
        'Connect arbitrary alias classes, projections and raw byte storage to calls.'),
    'static.local': ('project', 'ThorParsedPermission.everyWrite ThorParsedPermission.alias', 'C1 C6',
        'Approval for each listed assignment destination and flat writable alias in active declarations.',
        'Prove extraction completeness and permission preservation through all aliases.'),
    'static.effects': ('project', 'ThorParsedMandatory.allExits', 'C1 C6',
        'Recognized active pure bodies have nonempty legal projected paths.',
        'Relate those paths to every dynamic effect, loop and nonreturning edge.'),
    'static.contracts': ('project', 'ThorParsedMandatory.contracts ThorParsedMandatory.references', 'C1 C6',
        'Guarded releases on projected exits and approval at resolved contract uses.',
        'All caller continuations, loans, transfers, shared state and invalidation.'),
    'host.demand': ('project', 'ThorParsedDemand.ordered', 'C2 C4',
        'File plans determine lexical demand order for the admitted session.',
        'All resource, specialization and host-policy dependencies.'),
    'host.execution': ('project', 'ThorParsedHost.replay ThorParsedLink.complete', 'C2 C4',
        'Cold replay, matching receipt sites and proceeding outcomes for admitted jobs.',
        'Real host execution, failures, timeout and cache behavior.'),
    'host.material': ('project', 'ThorParsedLink.specialization', 'C2 C3',
        'Substituted literals belong to the same file, site and specialization.',
        'Nested owned values, fresh backing per use and lifetime at the call site.'),
    'dispatch.all': ('separate', 'ThorOccurrenceReceipt.admitted', 'C1 C2 C6',
        'Parsed receipts describe the occurrence input to later passes.',
        'Total dispatch across project, fast and fallback routes, including skipped work.'),
    'dispatch.local': ('project', 'ThorParsedRegion.assembled', 'C2',
        'Successful assembly uses the computed locals, body and result profile.',
        'Link source initialization and private slots through all grouped declarations.'),
    'dispatch.expressions': ('project', 'ThorExpressions.preserved', 'C2',
        'Evaluation of lowered supported expression trees agrees under linked operations.',
        'Prove every source operand selects the right operation and conversion.'),
    'dispatch.places': ('project', 'ThorAssignments.assignment', 'C2',
        'Captured destinations and ordered assignments within the instruction semantics.',
        'Dynamic and relative indices, all widths and projected alias failures.'),
    'dispatch.flow': ('project', 'ThorInvokeHistory.histories', 'C2',
        'Emitted regions agree for arbitrary call and loop depths, including suspension.',
        'Derive every generated exit, defer and cleanup from source semantics.'),
    'dispatch.calls': ('project', 'ThorParsedInvocation.allDepths', 'C2',
        'Linked calls agree at all depths on admitted profiles and frames.',
        'All dynamic identities, spreads, caller context and escaping callbacks.'),
    'dispatch.scalar': ('scalar', 'ThorScalarDriver.production ThorParsedFast.fallback', 'C2 C7',
        'Closed scalar grammar at widths of at least 32 bits, effective flags and exact delegation.',
        'Connect native selection and prove the result of the delegated fallback.'),
    'runtime.ownership': ('helper', 'ThorParsedHelpers.owned', 'C2 C3',
        'Fresh backing for successful closed helper materialization from a valid state.',
        'Link allocation, relocation, release, transfer and failure in project histories.'),
    'runtime.format': ('helper', 'ThorParsedPayload.value', 'C3',
        'Closed decimal fields and their temporary traces after operand recovery.',
        'Full formatting grammar, escaped fields and nested lifetimes.'),
    'runtime.numeric': ('helper', 'ThorParsedLibrary.same', 'C3',
        'Selected exact integer and rational operations on closed operands.',
        'Runtime representations, conversions, rounding and ownership in general calls.'),
    'runtime.collections': ('helper', 'ThorParsedHelpers.generated', 'C3',
        'One filtered integer range or precomputed row list.',
        'General iterators, keys, construction failures and owned elements.'),
    'runtime.libraries': ('helper', 'ThorParsedPayload.recovered', 'C3',
        'Closed operation packets, including one local integer map callback.',
        'Real helper bodies, SDK packages, arena, clone, sort and reduction.'),
    'workers.schedule': ('helper', 'ThorParsedLibrary.ordered', 'C3',
        'For map rows, collection order on every legal completed schedule.',
        'Prove launch and join progress, cleanup and scheduling in real workers.'),
    'workers.shared': ('gap', '', 'C3',
        'Independent map rows carry no shared ticket semantics.',
        'Connect shared borrows, pins, copies and last release to runtime handles.'),
    'printing.text': ('project', 'ThorParsedReadback.fresh', 'C1 C3 C7',
        'Fresh disk readback checks the full file list and reconstructs the plan.',
        'Independent Odin grammar and semantics outside the shared subset.'),
    'printing.names': ('project', 'ThorParsedRecipe.assembly ThorParsedReadback.aligned', 'C1 C3',
        'Aligned plans reconstruct the same modeled keys, entry and bodies.',
        'All generated names, imported helpers, reflected identities and linkage.'),
    'printing.origins': ('project', 'ThorParsedPublication.required ThorParsedSpans.span', 'C3 C7',
        'Ordered file coverage with consecutive bytes and bounded source origins.',
        'Relate generated sites to compiler diagnostics, tracing and debug locations.'),
}

# Inputs that B0 intentionally assigned elsewhere. Do not lose these on
# mixed routes, even when one B requirement already has a relevant lemma.
OTHER = {
    'selection.request': 'C1 C5', 'selection.files': 'C1 C5', 'selection.guards': 'C1',
    'selection.sdk': 'C1 C5', 'syntax.bytes': 'C1', 'syntax.edits': 'C1 C2',
    'syntax.packet': 'C1', 'static.diagnostics': 'C6', 'static.companions': 'D1',
    'cache.host': 'C4', 'cache.storage': 'C4', 'delivery.outputs': 'C5 C7',
    'delivery.handoff': 'C7', 'native.operations': 'D2', 'adapter.observations': 'D3',
}

# Per-rule review. Each route can cite ONE relevant partial result, or
# explicitly say why none is claimed. Never infer support from shared
# B0 inputs (e.g. map and sort both use runtime.collections).
# Entries are extent, interaction, and, for indexing only, representation.
# '-' means a missing link at this boundary. It says nothing about older
# isolated rule proofs. '/' is reserved for routes entirely outside B.
RULES = {
    'program-selection': ('/', '/'),
    'program-odin': ('/', 'printing.text'),
    'program-migration': ('-', '/'),
    'names-scope': ('binding.names', 'binding.calls'),
    'names-import': ('binding.names', '-'),
    'names-using': ('-', '-'),
    'names-location': ('printing.origins', '-'),
    'eval-order': ('dispatch.expressions', 'dispatch.calls'),
    'eval-choice': ('dispatch.expressions', 'dispatch.flow'),
    'eval-exit': ('dispatch.calls', 'dispatch.flow'),
    'eval-defer': ('dispatch.flow', 'dispatch.flow'),
    'eval-trap': ('dispatch.expressions', 'dispatch.flow'),
    'storage-generation': ('types.storage', '-'),
    'storage-access': ('types.layout', 'static.local'),
    'storage-clean': ('-', 'static.effects'),
    'binding-immutable': ('dispatch.local', '-'),
    'binding-slice': ('static.local', '-'),
    'expr-array': ('dispatch.expressions', '-'),
    'expr-membership': ('-', '-'),
    'expr-interval': ('-', '-'),
    'expr-constraint': ('-', 'binding.calls'),
    'expr-ternary': ('dispatch.expressions', 'dispatch.flow'),
    'expr-repeat': ('-', '-'),
    'expr-concat': ('-', '-'),
    'expr-power': ('runtime.numeric', '-'),
    'expr-struct': ('types.layout', '-'),
    'loop-typed': ('-', '-'),
    'index-sequence': ('dispatch.places', 'dispatch.places', '-'),
    'index-view': ('types.storage', '-'),
    'format-fields': ('runtime.format', 'runtime.format'),
    'format-life': ('runtime.format', '-'),
    'format-helpers': ('runtime.format', '-'),
    'collection-build': ('runtime.collections', '-'),
    'collection-set': ('-', '-'),
    'switch-result': ('-', '-'),
    'switch-skip': ('-', '-'),
    'switch-compare': ('-', '-'),
    'optional-panic': ('-', '-'),
    'optional-list': ('-', '-'),
    'optional-return': ('-', '-'),
    'expr-extrema': ('-', '-'),
    'call-default': ('types.values', 'binding.callbacks'),
    'call-type': ('-', '-'),
    'call-query': ('-', '-'),
    'call-site': ('printing.origins', '-'),
    'fn-input': ('static.effects', '-'),
    'fn-result': ('static.effects', '-'),
    'fn-named': ('static.effects', '-'),
    'fn-tail': ('/', '-'),
    'fn-callback': ('binding.callbacks', '-'),
    'fn-specialize': ('binding.calls', 'dispatch.calls'),
    'phase-run': ('host.material', '-'),
    'phase-policy': ('host.demand', 'host.demand'),
    'phase-switch': ('host.demand', '/'),
    'phase-cache': ('host.demand', '/'),
    'scope-owner': ('-', '-'),
    'contract-check': ('static.contracts', '-'),
    'contract-read': ('-', '-'),
    'contract-write': ('-', '-'),
    'contract-exclusive': ('-', '-'),
    'contract-consume': ('static.contracts', '-'),
    'contract-take': ('static.contracts', '-'),
    'contract-owns': ('-', '-'),
    'contract-drain': ('-', '-'),
    'contract-return-view': ('-', '-'),
    'contract-return-owned': ('-', '-'),
    'contract-guard': ('static.contracts', '-'),
    'contract-worker': ('-', '-'),
    'contract-shared': ('-', '-'),
    'number-big': ('runtime.numeric', 'runtime.ownership'),
    'attr-no-alloc': ('-', '-'),
    'attr-unused': ('-', '-'),
    'attr-ignore': ('-', '-'),
    'vet-verdict': ('-', '/'),
    'vet-edit': ('-', '/'),
    'tool-errors': ('printing.origins', '/'),
    'basic-import': ('-', '-'),
    'basic-map': ('-', '-'),
    'basic-pmap': ('workers.schedule', 'workers.schedule'),
    'basic-sort': ('-', '-'),
    'basic-arena': ('-', '-'),
    'basic-clone': ('-', '-'),
    'basic-hash': ('-', '-'),
    'basic-zip': ('-', '-'),
    'basic-reduce': ('-', '-'),
    'emit-readonly': ('-', '-'),
    'emit-resources': ('/', '/'),
    'emit-private': ('binding.callbacks', '-'),
    'emit-conversion': ('types.values', '-'),
    'emit-assignment': ('dispatch.places', 'dispatch.places'),
    'emit-policy': ('/', '-'),
    'emit-sdk': ('/', '/'),
    'emit-tracing': ('-', '-'),
    'emit-certificate': ('-', '/'),
}

# These joins are explicit audit items. A decision can use a general lemma
# about its instruction set without ever emitting that instruction.
JOINS = {
    'project / helper': ('runtime.format runtime.numeric runtime.collections workers.schedule',
        'Derive the call and its operands inside the delivered package. Execute its effects in the same world.'),
    'project / storage': ('types.storage runtime.ownership dispatch.calls',
        'Use the same live heap across calls, views, relocation, failed allocation, deferred cleanup and returned owners.'),
    'project / host': ('host.material dispatch.expressions runtime.ownership',
        'Carry nonliteral host graphs through reconstruction at each use, including lifetime and cleanup.'),
    'project / permissions': ('static.contracts static.effects binding.callbacks',
        'Derive the full dynamic exit and alias relation from active source, including indirect guarded transfers.'),
    'worker / shared state': ('workers.schedule workers.shared',
        'Link legal schedule progress to actual worker startup, pinning, joins and final release.'),
    'scalar / project': ('dispatch.scalar dispatch.all intent.behavior',
        'Prove native selection and delegation produce the intended output with the same effective flags and semantics.'),
    'source / target': ('printing.text printing.names printing.origins intent.behavior',
        'Validate the shared parser and binder independently against both languages, including unnamed temporaries and retained files.'),
}

# Check actual proof paths, separately from the broader COMPOSITION checks
# that intentionally also follow definitions and types.
CONNECTORS = {
    'project': ('ThorParsedTotal.selected ThorParsedTotal.staged ThorParsedTotal.reviewed '
                'ThorParsedTotal.accounting ThorParsedTotal.reason ThorParsedGraph.exact '
                'ThorParsedProgram.procedure ThorParsedTargets.derived ThorParsedReview.agreement '
                'ThorParsedDelivery.rejected ThorParsedDelivery.independent ThorParsedReadback.execution'),
    'helper': 'ThorParsedPayload.value ThorParsedLibrary.ordered ThorParsedHelpers.owned',
    'scalar': 'ThorParsedFast.exact ThorScalarRust.compiled ThorScalarNative.recognized',
}


def expected():
    by_path = {key: set(names.split()) for key, names in CONNECTORS.items()}
    for path, anchors, *_ in REVIEW.values():
        if path in by_path:
            by_path[path].update(anchors.split())
    return by_path


def named_proofs(theorems):
    """Join raw proof references to the declaration inventory by kernel identity."""
    names = {}
    for name, row in theorems.items():
        raw = row.get('kernelName', name)
        require(isinstance(raw,str) and raw and (name != raw) == row['private'] and raw not in names,
                f'{name}: missing or duplicate kernel identity')
        names[raw] = name
    return names


def kernel(theorems, rules, *, frontend=False):
    """Only run on freshly elaborated Lean output in check_vet_proof."""
    names = named_proofs(theorems)

    def uses(name):
        row = theorems.get(name, {})
        proofs = row.get('proofUses', [])
        deps = {s for ns in row.get('dependencies', {}).values() for s in ns}
        require(isinstance(proofs, list) and name in proofs and len(set(proofs)) == len(proofs)
                and set(proofs) <= deps, f'{name}: missing or inconsistent theorem paths')
        return {names[n] for n in proofs if n in names}

    all_uses = uses(ROOT)
    needed = expected()
    reviewed = {}
    for path, name in BRANCHES.items():
        branch = uses(name)
        require(branch <= all_uses, f'{path}: disconnected decision proof')
        missing = needed[path] - branch
        require(not missing, f'{path}: missing proof references {sorted(missing)}')
        reviewed[path] = sorted(branch)
    require(not all_uses - {ROOT} - set().union(*reviewed.values()),
            'unassigned proof outside the three decisions')
    independent = {n for path, names, *_ in REVIEW.values() if path == 'separate' for n in names.split()}
    require(not independent & all_uses, 'review newly connected separate lemmas')
    # Keep all previously scoped claims visible, including those reused by
    # no B12 proof. An older result may be superseded by a different proof.
    # Following a theorem does not establish the old obligation at a new scope.
    scoped = {}
    for key, rule in rules.items():
        for goal, row in rule['obligations'].items():
            if not row['model']:
                continue
            cited = set(row['claims']) | set(row['composition'])
            require(cited and cited <= theorems.keys(), f'{key}/{goal}: missing scoped theorem')
            scoped[key+'/'+goal] = dict(cited=sorted(cited),
                references={k: sorted(cited.intersection(v)) for k,v in reviewed.items()})
    evidence = dict(root=ROOT, decisions=reviewed, scoped=scoped,
                    separate=sorted(n for n in theorems if n.startswith(('ThorParsed', 'ThorOccurrence'))
                                    and not theorems[n]['private'] and n not in all_uses))

    if frontend:
        paths = {}
        for decision, required in FRONTEND.items():
            seen = uses(decision)
            missing = required - seen
            require(not missing, f'{decision}: missing frontend proof references {sorted(missing)}')
            paths[decision] = sorted(seen)
        # Retain the earlier C1 check at its original entry. A new
        # parallel branch must not hide a broken request proof.
        request = set(paths['ThorC1Driver.fromRequest'])
        require(all_uses <= request and all(set(p) <= request for name, p in paths.items()
                                             if name.startswith('ThorC1Driver.') or
                                             name.startswith('ThorC1Bindings.')),
                'disconnected frontend request')
        entry = set(paths[NATIVE])
        require(all(set(p) <= entry for name, p in paths.items() if name not in PREFIX),
                'disconnected frontend proof')
        require(all(set(p) <= set(paths[SCANNER]) for p in paths.values()),
                'disconnected frontend proof')
        evidence['frontend'] = paths
    return evidence


def inventory(report, *, review=REVIEW, rules=RULES, joins=JOINS):
    """Check the complete review against the current open scopes and B0."""
    work = report['composition_work']
    req, routes = work['requirements'], work['routes']
    require(review.keys() == {k for k, v in req.items() if v['owner']}, 'B13 requirement mismatch')
    require(OTHER.keys() == {n for v in routes.values() for n in v['other']}, 'B13 non-B input mismatch')
    require(rules.keys() == report['rules'].keys(), 'B13 rule mismatch')
    require(joins.keys() == JOINS.keys(), 'B13 missing combination')
    whole = review.keys() - {k for row in routes.values() for k in row['inputs']}
    require(whole == {'intent.behavior', 'dispatch.scalar'}, 'B13 whole-program scope mismatch')
    cases, obligations, combinations = {}, {}, {}
    steps = {f'C{i}' for i in range(1, 8)} | {'D1', 'D2', 'D3'}
    for key, (path, anchors, next_steps, scope, gap) in review.items():
        names = anchors.split()
        require(path in {*BRANCHES, 'separate', 'gap'} and bool(names) == (path != 'gap')
                and len(set(names)) == len(names) and scope.strip() and gap.strip(),
                f'{key}: invalid evidence or scope')
        require(all(n in report['theorems'] and not report['theorems'][n]['private'] for n in names),
                f'{key}: missing public proof')
        cases[key] = dict(owner=req[key]['owner'], path=path, theorems=names,
                          next=next_steps.split(), scope=scope, gap=gap)
    handoff = {**{k: v['next'] for k,v in cases.items()}, **{k:v.split() for k,v in OTHER.items()}}
    for key, targets in handoff.items():
        require(targets and set(targets) <= steps and len(set(targets)) == len(targets),
                f'{key}: invalid handoff')
    for name, (references, remaining) in joins.items():
        keys = references.split()
        require(len(keys) == len(set(keys)) >= 2 and set(keys) <= cases.keys() and remaining.strip(),
                f'{name}: incomplete combination')
        combinations[name] = dict(inputs=keys, gap=remaining)
    for key, witnesses in rules.items():
        require(1 <= len(witnesses) <= 3, f'{key}: missing or extra classifications')
        kinds = ('extent', 'interaction', 'representation')[:len(witnesses)]
        for kind, witness in zip(kinds, witnesses, strict=True):
            tag = key+'/'+kind
            require(tag in routes, f'{tag}: stale B13 classification')
            row = routes[tag]
            goal = report['rules'][key]['obligations'][kind]
            require(not goal['model'] and goal['scope'].strip() and
                    row['inputs'] == report['rules'][key]['correspondence']['inputs'][kind],
                    f'{tag}: changed open scope or inputs')
            require((witness == '/') == (not row['steps']), f'{tag}: misplaced non-B obligation')
            if witness in ('/', '-'):
                path = 'outside' if witness == '/' else 'gap'
                evidence = None
            else:
                require(witness in row['inputs'] and witness in cases and cases[witness]['theorems'],
                        f'{tag}: unrelated proof')
                path, evidence = cases[witness]['path'], witness
            obligations[tag] = dict(scope=goal['scope'], path=path, partial=evidence,
                inputs=row['inputs'], other=row['other'],
                next=sorted({stage for fact in row['inputs'] for stage in handoff[fact]}))
    require(obligations.keys() == routes.keys() and len(obligations) == report['counts']['open'],
            'B13 open obligation mismatch')
    return dict(root=ROOT, decisions=BRANCHES, requirements=cases, combinations=combinations,
                whole=sorted(whole),
                obligations=obligations, counts=dict(Counter(o['path'] for o in obligations.values())))


def render(audit):
    counts = audit['counts']
    summary = ', '.join(f"{counts.get(k,0)} {k}" for k in ('project','helper','separate','gap','outside'))
    lines = ['# 8.13B13 · Post-composition audit', '',
             'Generated by `python3 tools/check_semantics.py --write` from the '
             '[review](../../tools/translation_post.py). See the [B12 boundary](translation-813.md#reading-the-b12-result) '
             'and [B0 assignments](translation-813.md#b--composition-work-in-order).', '',
             f"Of the {sum(counts.values())} open obligations, the review identifies {summary}. "
             "These counts classify related evidence. They give no additional proof credit. "
             "Two B requirements, `intent.behavior` and `dispatch.scalar`, have no individual open route. "
             "They still apply to the overall result.", '',
             'Every obligation below remains open at its original scope. A partial result covers only the '
             'specific part named in the first table. '
             'The project, helper and scalar decisions have different inputs. Separate lemmas are outside '
             'all three proof paths. A gap means no applicable B13 result is claimed. Outside means the '
             'obligation has no B input. Neither label discards earlier proofs.', '',
             'The source inventory checks the mapping. The Lean audit separately follows theorem references '
             'in proof terms for each decision. This excludes references found only by unfolding definitions '
             'or inspecting theorem statements. Even a proof reference does not show that a particular source '
             'will translate successfully. See `assumptions.post` in the kernel premises export for the lists, including previously scoped claims.', '',
             '## Requirements', '',
             '| B0 | Requirement | Path | Relevant result | Still needed | Follow-up |',
             '| --- | --- | --- | --- | --- | --- |']
    for key, row in sorted(audit['requirements'].items(), key=lambda kv: int(kv[1]['owner'][1:])):
        refs = ' '.join(f'[`{n}`](../../proofs/{n.partition(".")[0]}.lean)' for n in row['theorems'])
        lines.append(f"| {row['owner']} | `{key}` | {row['path']} | {row['scope']} {refs} | "
                     f"{row['gap']} | {', '.join(row['next'])} |")
    lines.extend(['', '## Missing combinations', '',
                  'These obligations cross existing proof boundaries. They need a common input, '
                  'state and observation. The listed C and D handoffs are necessary even after '
                  'extending the models.', ''])
    for key, row in audit['combinations'].items():
        lines.append(f"- **{key}** — {row['gap']} ({', '.join(row['inputs'])})")
    lines.extend(['', '## Open obligations', '',
                  'The rows give one relevant result where available. Each row keeps all of its '
                  'original dependencies in `post_composition.obligations` in the JSON inventory. '
                  'Every route also needs the general availability and delivery proofs in C6–C7 '
                  'and the final D audit.', '',
                  '| Obligation | Path | Partial evidence | Open scope | Follow-up |',
                  '| --- | --- | --- | --- | --- |'])
    for tag, row in audit['obligations'].items():
        ref = f"`{row['partial']}`" if row['partial'] else '—'
        scope = row['scope'].replace('|', r'\|')
        lines.append(f"| [`{tag}`](../language-rules.md#{tag.split('/')[0]}) | {row['path']} | "
                     f"{ref} | {scope} | {', '.join(row['next'])} |")
    return '\n'.join(lines)+'\n'
