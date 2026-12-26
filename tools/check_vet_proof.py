"""Recheck the Lean model, its compiled-in table and optional source fixtures."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

if __package__:
    from .scope_ast import language
    from . import check_semantics, check_vet_source as replay, translation_coverage
    from . import translation_correspondence as correspondence, translation_assumptions, translation_post
else:
    from scope_ast import language
    import check_semantics
    import check_vet_source as replay
    import translation_coverage
    import translation_correspondence as correspondence, translation_assumptions, translation_post


ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / 'proofs/VetAccess.lean'
TABLE = ROOT / 'rust/src/memory_access.rs'


def lean(*options, model=MODEL):
    if model.stem in ('VetOwnership', 'VetTickets', 'VetVerdict', 'VetWorkers'):
        # Importable alongside VetAccess, which already defines a main.
        dependencies = ('VetOwnership',) if model.stem == 'VetTickets' else ()
        with replay.kernel((*dependencies, model.stem)) as (run, script):
            script.write_text(f'import {model.stem}\ndef main := {model.stem}.emit\n', encoding='utf-8')
            return run('--run', str(script), *options)
    try:
        result = subprocess.run(['lean', '-DwarningAsError=true', '--run', str(model), *options],
                                cwd=ROOT, stdout=subprocess.PIPE, text=True, encoding='utf-8')
    except FileNotFoundError:
        sys.exit('This check requires Lean 4 on PATH. Ordinary builds use the checked-in table.')
    if result.returncode or not result.stdout:
        sys.exit(result.stdout or 'Lean failed to check the model.')
    return result.stdout


def scalar_driver(root):
    """Load the five bounded Rust inputs to the scalar driver proof audit.

    Keep extraction separate from comparison. Send the literal text to Lean,
    never a Python decision about whether the implementation matches. The
    ordinary source audit also pins the complete files surrounding the spans.
    """
    files = {k:(root/'rust/src'/f'{k}.rs').read_text(encoding='utf8') for k in ('main','project')}
    anchors = (
        ('select','main','    let loaded = match Project::start','    let mut project = thor_compiler::profile'),
        ('start','project','    pub fn start(','    fn prepare(mut'),
        ('route','project','    fn scalar_file(','    fn validate_output('),
        ('retirement','project','            let live = files.keys()','            atomic_write(&manifest_path, &complete)?;'),
        ('backend','project','        command.arg(delivery_plan::verb(','        if !self.options.raw_diagnostics'),
    )
    inputs = []
    for name, file, begin, end in anchors:
        text = files[file]
        if text.count(begin) != 1:
            raise ValueError(f'{file}.rs: expected one scalar {name} entry')
        start = text.index(begin)
        fragment = text[start:text.index(end, start+len(begin))]
        literal = json.dumps(fragment, ensure_ascii=False)
        inputs.append(f"""
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example : {literal}.toList = ThorScalarDriver.{name}Text.toList := by decide +kernel
""")
    return ''.join(inputs)


def directory_driver(root):
    """Check the actual call site, including the error path before spawn."""
    text = (root/'rust/src/project.rs').read_text(encoding='utf8')
    begin = '            let check = scalar_directory::prepare(self)?;'
    end = '                    Ok(evaluationexec::Captured'
    if (text.count(begin) != 1 or text.count(end) != 1 or
            text.count('#[path = "scalar_directory.rs"]\nmod scalar_directory;') != 1 or
            text.count('#[path = "scalar.rs"]\nmod scalar;') != 1):
        raise ValueError('expected one scalar directory adapter and launch site')
    start = text.index(begin)
    literal = json.dumps(text[start:text.index(end, start)], ensure_ascii=False)
    return f"""
set_option maxRecDepth 10000 in
example : {literal}.toList = ThorHandoffInstalled.hook.toList := by decide +kernel
"""


def audit_script(models, claims, definitions=(), *, premises=None):
    """Use Lean's declaration inventory, including private helpers and definitions.

    The explicit public names are a deletion guard, not the scope of the audit.
    Inspect modules rather than namespaces (several files extend VetFn).
    """
    imports = ''.join(f'import {name}\n' for name in models)
    # Put each list in a separate definition. Even lists of short lists
    # can be inlined into one large run_cmd when all three inventories grow.
    chunks = []

    def batches(prefix, items):
        items = list(items)
        refs = []
        for i in range(0, len(items), 64):
            key = f'thorAudit{prefix}{i}'
            names = ', '.join('`' + name for name in items[i:i+64])
            chunks.append(f'private def {key} : List Lean.Name := [{names}]\n')
            refs.append(key)
        return ', '.join(refs)

    names = batches('Modules', models)
    defs = batches('Definitions', definitions)
    required = batches('Theorems', claims)
    extra = ''
    if premises is not None:
        selected = batches('Premises', premises)
        roots = ', '.join('`' + k for k in translation_assumptions.ROOTS if k in premises)
        decisions = ', '.join('`' + k for k in [translation_post.ROOT, *translation_post.BRANCHES.values(),
                                               *translation_post.FRONTEND]
                              if k in premises)
        extra = (ROOT/'tools/translation_premises.lean').read_text(encoding='utf8') + f"""
set_option maxHeartbeats 20000000 in
set_option pp.fullNames true in
run_cmd Lean.Elab.Command.liftTermElabM do
  ThorPremiseAudit.inspect [{names}].flatten [{selected}].flatten [{roots}] [{decisions}]
"""
    if 'ThorScalarDriver' in models:
        extra += scalar_driver(ROOT)
    if 'ThorHandoffInstalled' in models:
        extra += directory_driver(ROOT)
    return 'import Lean\n' + imports + ''.join(chunks) + r"""
open Lean
run_cmd do
  let env ← getEnv
  let mut n := 0
  let mut thms := 0
  let mut seen : NameSet := {}
  let mut symbols : NameSet := {}
  for mod in ([""" + names + """] : List (List Name)).flatten do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      -- Compiler-generated unsafe code cannot appear in a kernel proof.
      if info.isUnsafe then continue
      n := n + 1
      if info.isTheorem then
        thms := thms + 1
        seen := seen.insert info.name
      else
        symbols := symbols.insert info.name
      for ax in ← collectAxioms info.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{mod}: {info.name} depends on {ax}"
  for batch in ([""" + required + """] : List (List Name)) do
    for claim in batch do
      unless seen.contains claim do throwError "missing theorem {claim}"
  for batch in ([""" + defs + """] : List (List Name)) do
    for symbol in batch do
      unless symbols.contains symbol do throwError "missing model declaration {symbol}"
  IO.println s!"Audited {n} declarations including {thms} theorems."
""" + extra


def read_premises(output, theorems, models):
    """Cross-check both public and private entries against their defining modules."""
    rows = {'theorem': {}, 'structure': {}}
    for line in output.splitlines():
        if not line.startswith('PREMISE '):
            print(line)
            continue
        row = json.loads(line[len('PREMISE '):], object_pairs_hook=check_semantics.unique)
        kind, name = row.pop('kind'), row.pop('name')
        if (kind not in rows or name in rows[kind] or row['module'] not in models or
                not row['statement'] or not row['signature'] or not isinstance(row['binders'], list)):
            raise ValueError(f'unreviewed or duplicate premise entry: {name}')
        row['signature'] = hashlib.sha256(row['signature'].encode()).hexdigest()
        rows[kind][name] = row
    if rows['theorem'].keys() != theorems.keys():
        raise ValueError(f'premise inventory mismatch: {sorted(rows["theorem"].keys() ^ theorems.keys())}')
    for name, row in rows['theorem'].items():
        entry = theorems[name]
        if entry['file'] != 'proofs/' + row['module'] + '.lean' or entry['private'] != row['private']:
            raise ValueError(f'wrong theorem origin or visibility: {name}')
    return rows


def premise_index(rows, data):
    """Keep each module's signatures independent of inventory and import order."""
    owners = {m: k for k,f in data['interfaces'].items() for m in f['modules']}
    records = {m: [] for m in owners}
    for kind, entries in rows.items():
        for name, row in entries.items():
            module = row['module']
            for item in [row, *row['binders']]:
                item['interfaces'] = sorted({owners[m] for m in [module, *item['references']]})
            records[module].append((kind, name, row['private'], row['signature']))
    return {module: hashlib.sha256(json.dumps(sorted(entries)).encode()).hexdigest()
            for module, entries in sorted(records.items())}


def check_inventory(models, paths):
    files = {'.'.join(path.relative_to(MODEL.parent).with_suffix('').parts): path for path in paths}
    if set(models) != files.keys():
        sys.exit(f'Proof module inventory mismatch: {sorted(set(models) ^ files.keys())}')
    # Check the repository's one-module-per-import headers before a clean
    # rebuild. Lean itself still resolves and checks every dependency.
    built = set()
    for name in models:
        for line in files[name].read_text(encoding='utf8').splitlines():
            words = line.split()
            if len(words) >= 2 and words[0] == 'import':
                dep = words[1]
                if dep in files and dep not in built:
                    sys.exit(f'Proof module order: {name} requires {dep} first')
        built.add(name)


def check_models(premises=None):
    # A theorem may compile even if it depends on an unproved assumption.
    # Inspect transitive dependencies of the claims used in certificates.
    groups = [
        ((*replay.OWNERSHIP, 'VetTickets', 'VetChecks', 'VetWorkers'), tuple('VetOwnership.' + rule for rule in (
            'accessible_generation', 'callback_effect', 'all_origins', 'joined_view', 'no_stale', 'exclusive_until_last_use',
            'before_registration', 'after_registration', 'unwind_live',
            'no_double_cleanup', 'unique_cleanup', 'branch', 'loop',
            'rename', 'retire_rename', 'transfer_exact', 'partial_move', 'independent_copy',
            'permission_refinement', 'recursive_rule', 'borrow_step', 'borrow_history',
            'returned_field', 'specialized_alias', 'mutual_rule', 'payload_lifetime',
            'callback_origins', 'interface_preserves_results', 'stale_ticket',
            'checked_refinement', 'specialized_refinement', 'specialize_callback')) + (
            'VetGenerations.allocated', 'VetGenerations.dropped', 'VetGenerations.move_expires_aliases',
            'VetGenerations.path_covered', 'VetGenerations.access_exact',
            'VetGenerations.loan_never_releases', 'VetGenerations.release_expires',
            'VetFlow.return_bypasses', 'VetFlow.defer_order', 'VetFlow.repeat_safe',
            'VetFlow.no_fault', 'VetFlow.clean_exit', 'VetFlow.frame_exact',
            'VetFlow.caller_preserved', 'VetFlow.callee_obligations', 'VetFlow.target_coverage',
            'VetWorkers.recursive_send',
            'VetWorkers.recursive_sync',
            'VetWorkers.unique_fields',
            'VetWorkers.copy_separation',
            'VetWorkers.snapshot_release_once',
            'VetWorkers.active_guard_pins',
            'VetWorkers.partition_end',
            'VetWorkers.partition_step',
            'VetWorkers.partition_disjoint',
            'VetWorkers.unique_lane', 'VetWorkers.partition_covers',
            'VetWorkers.local_view', 'VetWorkers.partition_order_independent',
            'VetWorkers.subrange_exclusive',
            'VetWorkers.scoped_restoration',
            'VetWorkers.enqueue_room',
            'VetWorkers.enqueue_distinct',
            'VetWorkers.dequeue_once',
            'VetWorkers.no_empty_receive',
            'VetWorkers.close_empty',
            'VetWorkers.cancel_excludes_delivery',
            'VetWorkers.fetch_order',
            'VetWorkers.atomic_conditional',
            'VetWorkers.range_table',
            'VetWorkers.queue_invariant',
            'VetWorkers.replay_authority', 'VetWorkers.allows_iff', 'VetWorkers.projection_exact',
            'VetWorkers.explanation_exact', 'VetWorkers.conflict_requires_live',
            'VetWorkers.expired_exact', 'VetWorkers.view_requires_nonowner',
            'VetWorkers.repeated_requires_alias',
            'VetWorkers.install_safe', 'VetWorkers.wait_exact', 'VetWorkers.close_all',
            'VetWorkers.loans_preserved', 'VetWorkers.retire_ticket', 'VetWorkers.ticket_stays_closed',
            'VetWorkers.schedule_safe', 'VetWorkers.completed_fifo',
            'VetWorkers.exclude', 'VetWorkers.no_transfer', 'VetWorkers.ready',
            'VetWorkers.start_safe', 'VetWorkers.close_safe', 'VetWorkers.split_disjoint',
            'VetWorkers.all_readers', 'VetWorkers.other_survives', 'VetWorkers.retire',
            'VetWorkers.join_once', 'VetWorkers.no_early_join', 'VetWorkers.preserves',
            'VetWorkers.no_revival', 'VetWorkers.final_release', 'VetWorkers.accumulated',
            'VetTickets.initial_valid', 'VetTickets.corresponds', 'VetTickets.account',
            'VetTickets.no_resurrection', 'VetTickets.copied_ticket_closes_once',
            'VetTickets.owner_present', 'VetTickets.library_guards', 'VetTickets.destroy_exact',
            'VetVerdict.safe_exact', 'VetVerdict.unsafe_exact', 'VetVerdict.exhausted',
            'VetAccess.exact_on_trees', 'VetAccess.exact_on_plans', 'VetAccess.fixture_exact',
            'VetAccess.rejection_exact', 'VetAccess.rejection_excludes_certificate',
            'VetVerdict.observation_exact', 'VetVerdict.outstanding_sticks',
            'VetVerdict.replace_preserves', 'VetVerdict.discharge_exact', 'VetReplay.verified', 'VetFlow.transfer_checked',
            'ThorSource.bind_new', 'ThorSource.bind_other', 'ThorSource.scope_restores',
            'ThorSource.automatic_order', 'ThorSource.registration_order', 'ThorSource.from_source',
            'ThorSource.unique_translation', 'ThorSource.no_certificate_on_gap', 'OdinReplay.same_access', 'OdinReplay.preservation')),
        ((*replay.FUNCTIONS, 'ThorLower', 'ThorTokens', 'ThorFrontAlphabet', 'ThorFrontLex', 'ThorInput', 'ThorOrigins', 'ThorPackage', 'ThorSemantics', 'ThorTranslation', 'ThorExpr', 'ThorSets', 'ThorControl', 'ThorStorage', 'ThorResolve', 'ThorPhase',
          'ThorAccounting', 'ThorCore', 'ThorInterfaces', 'ThorProgram', 'ThorHeap', 'ThorEvaluation', 'ThorValues', 'ThorTree', 'ThorSteps', 'ThorStructured',
          'ThorCalls', 'ThorFrames', 'ThorCallParse', 'ThorCallInput',
          'ThorLive', 'ThorHandoff', 'ThorLifetime', 'ThorUnwind', 'ThorOwnerParse', 'ThorOwnerInput',
          'ThorDuties', 'ThorChecks', 'ThorStatic', 'ThorStaticParse', 'ThorCaller', 'ThorStaticInput', 'ThorCheckedFn',
          'ThorEval', 'ThorLibrary', 'ThorNumeric', 'ThorFields', 'ThorIdentity', 'ThorDispatch', 'ThorNested', 'ThorCompose', 'ThorProducts', 'ThorFlow', 'ThorLink', 'ThorSyntax', 'ThorNames', 'ThorSafety', 'ThorParallel', 'ThorWorkspace', 'ThorCertificate', 'ThorRegions', 'ThorContracts',
          'ThorCompute', 'ThorDigits', 'ThorPayload', 'ThorFresh', 'ThorReuse',
          'ThorRunParse', 'ThorRunOutput', 'ThorRunInput', 'ThorRunPackage',
          'ThorHelpers', 'ThorCollections', 'ThorForeign', 'ThorWorkers',
          'ThorSchedule', 'ThorMailbox', 'ThorServices', 'ThorServiceInput', 'ThorTrace',
          'ThorDelivery', 'ThorPipeline', 'ThorWhole', 'ThorBoundary', 'ThorIndexPlan', 'ThorIndex', 'ThorIndexBytes',
          'ThorIndexDecode', 'ThorIndexBridge', 'ThorIndexSource', 'ThorIndexRoute',
          'ThorIndexOdin', 'ThorIndexDelivery', 'ThorIndexFrontend', 'ThorIndexRows',
          'ThorIndexDispatch', 'ThorIndexCache', 'ThorIndexArena', 'ThorIndexProduction',
          'ThorIndexExternal', 'ThorIndexProtocol', 'ThorIndexResolve', 'ThorIndexState', 'ThorIndexPublish',
          'ThorIndexReplay', 'ThorIndexProgram', 'ThorIndexExpressions', 'ThorIndexGeneral', 'ThorIndexRendering', 'ThorIndexStorage',
          'ThorExprPlan', 'ThorExprScope', 'ThorExprCapture', 'ThorExprNative', 'ThorExprEmission',
          'ThorExprComposition', 'ThorExprTree', 'ThorExprReplay', 'ThorExprDelivery',
          'ThorTyped', 'ThorTypedSource', 'ThorTypedOdin', 'ThorTypedBridge', 'ThorTypedResults',
          'ThorTypedContexts', 'ThorTypedBatch', 'ThorTypedStorage', 'ThorTypedPrograms',
          'ThorTypedSteps', 'ThorTypedSimulation', 'ThorTypedPaths', 'ThorTypedRewrites', 'ThorTypedOccurrence',
          'ThorExtensionData', 'ThorExtensionSelect', 'ThorExtension',
          'ThorProduction', 'ThorProductionBytes', 'ThorProductionReplay',
          'ThorFrontBytes', 'ThorFrontPolicy', 'ThorFrontRank', 'ThorFrontLookup',
          'ThorFrontUses', 'ThorFrontReplay', 'ThorFrontRoles', 'ThorFrontPackage',
          'ThorFrontSyntax', 'ThorFrontFrames', 'ThorFrontOverlay', 'ThorFrontResolve', 'ThorFrontParser', 'ThorFrontParse', 'ThorFrontGrammar', 'ThorLocalSource', 'ThorFrontMemo', 'ThorFrontCache', 'ThorFrontRange',
          'ThorFrontFiles', 'ThorFrontScore', 'ThorFrontInfer', 'ThorFrontScope', 'ThorLocalTyping', 'ThorLocalAccess', 'ThorLocalEmission', 'ThorLocalPlan', 'ThorLocalNative', 'ThorFrontArguments',
          'ThorFrontDispatch', 'ThorFrontRead',
          'ThorFrontWalk', 'ThorFrontDiscovery', 'ThorFrontGraph', 'ThorFrontInstances',
          'ThorFrontSpecialize', 'ThorFrontCallable', 'ThorFrontConstant', 'ThorFrontWhere', 'ThorFrontStructure', 'ThorFrontCatalog',
          'ThorFrontApply', 'ThorFrontResults', 'ThorFrontFlow', 'ThorFrontExpr',
          'ThorFrontBodies', 'ThorFrontCompose', 'ThorFrontTargets', 'ThorFrontJoin', 'ThorFrontReuse',
          'ThorFrontClosure', 'ThorFrontProject', 'ThorFrontUnified', 'ThorFrontHistory', 'ThorFrontCanonical',
          'ThorFrontOrigin', 'ThorLocalHistory', 'ThorComposition', 'ThorCompositionPilot',
          'ThorScalarOps', 'ThorExpressions', 'ThorExpressionOps', 'ThorExpressionLink',
          'ThorExpressionLocal', 'ThorExpressionSlots',
          'ThorPlaceBounds', 'ThorPlaceMemory', 'ThorPlaceOps', 'ThorAssignments',
          'ThorPlaceComposition', 'ThorRegionExit', 'ThorRegionSwitch', 'ThorRegionLoops',
          'ThorRegionCode', 'ThorRegionProof', 'ThorRegionLocal',
          'ThorInvokePlan', 'ThorInvokeFrame', 'ThorInvokeProgram', 'ThorInvokeOrder',
          'ThorInvokeControl', 'ThorInvokeHistory', 'ThorInvokeLink', 'ThorInvokePilot',
          'ThorElabTypes', 'ThorElabLayout', 'ThorElabFields', 'ThorElabGeneric', 'ThorElabRank',
          'ThorElabSpecialize', 'ThorElabCall', 'ThorElabProgram', 'ThorElabClient',
          'ThorPermitAccess', 'ThorPermitStorage', 'ThorPermitContract', 'ThorPermitOwners',
          'ThorPermitFlow', 'ThorPermitSession', 'ThorPermitGraph', 'ThorPermitProgram',
          'ThorStageDemand', 'ThorStagePlan', 'ThorStageSnapshot', 'ThorStageMaterial',
          'ThorStageExecute', 'ThorStageCache', 'ThorStageSchedule', 'ThorStageProgram',
          'ThorHelperEffects', 'ThorHelperText', 'ThorHelperFormat', 'ThorHelperCollect',
          'ThorHelperInteger', 'ThorHelperRatio', 'ThorHelperWorkers', 'ThorHelperCode', 'ThorHelperProgram',
          'ThorProjectConfig', 'ThorProjectChoice', 'ThorProjectPaths', 'ThorProjectGraph',
          'ThorProjectUnits', 'ThorProjectScope', 'ThorProjectBindings', 'ThorProjectLink',
          'ThorProjectProgram'),
         ('VetSource.safe_of_check', 'VetSource.clean_of_check', 'VetSource.walk_checks',
          'VetStorage.grow_alias', 'VetStorage.byte_range', 'VetFn.scoped_floor',
          'VetFn.safe_for_all_callers', 'VetFn.complete', 'VetFn.graph_floor',
          'VetFn.dispatch', 'VetFn.callback_coverage', 'VetFn.forwarded_coverage',
          'VetFn.postcondition', 'VetFn.resume_parent', 'VetFn.import_result', 'VetFn.import_scalar',
          'ThorBindings.complete', 'ThorTypes.coverage', 'ThorRepeat.arbitrary_trips',
          'ThorRepeat.countdown', 'ThorRepeat.all_depths', 'ThorEffects.replay',
          'ThorEffects.promoted_leaf', 'ThorLower.preserves', 'ThorTranslation.validated',
          'ThorTranslation.composed', 'ThorAccounting.exactly_one', 'ThorAccounting.no_gap',
          'ThorCore.returned', 'ThorCore.fits', 'ThorCore.deterministic', 'ThorCore.update_field',
          'ThorProgram.program', 'ThorProgram.assertion_result', 'ThorProgram.printed',
          'ThorValues.conversion', 'ThorValues.operators', 'ThorTree.nesting', 'ThorTree.capture',
          'ThorScalarOps.roundTrip', 'ThorScalarOps.two', 'ThorExpressions.preserved',
          'ThorExpressions.conforms', 'ThorExpressions.inspected', 'ThorExpressionOps.linked',
          'ThorExpressionLink.derived', 'ThorExpressionLink.link', 'ThorExpressionLocal.composed',
          'ThorExpressionSlots.noFallback', 'ThorExpressionSlots.effects',
          'ThorPlaceBounds.keyValue', 'ThorPlaceBounds.boundSame', 'ThorPlaceBounds.indexInside',
          'ThorPlaceBounds.sliceInside', 'ThorPlaceMemory.visible', 'ThorPlaceMemory.stale',
          'ThorPlaceOps.bytes', 'ThorPlaceOps.indexOrder', 'ThorPlaceOps.sliceOrder',
          'ThorAssignments.order', 'ThorAssignments.prefixFailure', 'ThorAssignments.assignment',
          'ThorPlaceComposition.overlap', 'ThorPlaceComposition.compoundOrder',
          'ThorPlaceComposition.composed', 'ThorPlaceComposition.canonical',
          'ThorPlaceComposition.initializer', 'ThorPlaceComposition.afterLocal',
          'ThorPlaceComposition.previousRead', 'ThorPlaceComposition.previousWrite',
          'ThorPlaceComposition.previousSlice',
          'ThorRegionExit.unwind', 'ThorRegionExit.lifo', 'ThorRegionExit.located',
          'ThorRegionExit.nativeSnapshot',
          'ThorRegionExit.lateSnapshot', 'ThorRegionExit.propagated',
          'ThorRegionSwitch.selection', 'ThorRegionSwitch.switchWrite',
          'ThorRegionLoops.fallthrough', 'ThorRegionLoops.checkedVisit', 'ThorRegionLoops.iteration',
          'ThorRegionCode.scheduled', 'ThorRegionCode.canonical', 'ThorRegionProof.more',
          'ThorRegionProof.unique', 'ThorRegionProof.disjoint', 'ThorRegionProof.outcome',
          'ThorRegionProof.complete', 'ThorRegionProof.contextual', 'ThorRegionLocal.declaration',
          'ThorRegionLocal.scope', 'ThorRegionLocal.infinite',
          'ThorInvokePlan.parameters', 'ThorInvokePlan.dynamicTarget', 'ThorInvokePlan.incompatible',
          'ThorInvokePlan.width', 'ThorInvokeLink.initializer',
          'ThorInvokeFrame.copied', 'ThorInvokeFrame.retired', 'ThorInvokeFrame.survive',
          'ThorInvokeProgram.dispatch', 'ThorInvokeProgram.activation', 'ThorInvokeProgram.recursion',
          'ThorInvokeOrder.expressions', 'ThorInvokeControl.regions', 'ThorInvokeHistory.deeper',
          'ThorInvokeHistory.diagonal', 'ThorInvokeHistory.complete', 'ThorInvokeLink.implementation',
          'ThorInvokeLink.nilCallback', 'ThorInvokeLink.canonical', 'ThorInvokeLink.infinite',
          'ThorInvokePilot.total', 'ThorInvokePilot.agreement', 'ThorInvokePilot.realized',
          'ThorInvokePilot.scalarImport', 'ThorInvokePilot.echoReply',
          'ThorElabTypes.reads', 'ThorElabTypes.substitution', 'ThorElabTypes.identityOf',
          'ThorElabLayout.layout', 'ThorElabLayout.bounded', 'ThorElabLayout.separate',
          'ThorElabFields.nested', 'ThorElabFields.project', 'ThorElabFields.stride',
          'ThorElabFields.expansion', 'ThorElabFields.operations', 'ThorElabGeneric.order',
          'ThorElabGeneric.preserves', 'ThorElabRank.exactCandidate', 'ThorElabRank.conserved',
          'ThorElabRank.selection', 'ThorElabRank.sound', 'ThorElabRank.exactWinners',
          'ThorElabSpecialize.injective', 'ThorElabSpecialize.stable', 'ThorElabSpecialize.reflected',
          'ThorElabCall.linked', 'ThorElabCall.destination', 'ThorElabCall.moved',
          'ThorElabProgram.valid', 'ThorElabProgram.delivered', 'ThorElabProgram.composition',
          'ThorElabClient.localTypes', 'ThorElabClient.allOperations',
          'ThorPermitAccess.exact', 'ThorPermitAccess.lowered', 'ThorPermitAccess.stale',
          'ThorPermitStorage.readable', 'ThorPermitStorage.sequence',
          'ThorPermitContract.simultaneous', 'ThorPermitContract.erasedCall', 'ThorPermitContract.outputs', 'ThorPermitContract.drained',
          'ThorPermitOwners.preservation', 'ThorPermitOwners.reads', 'ThorPermitOwners.promotion',
          'ThorPermitOwners.erased', 'ThorPermitOwners.untagged',
          'ThorPermitOwners.planned', 'ThorPermitOwners.occurrences', 'ThorPermitOwners.uniqueFlags',
          'ThorPermitFlow.agreement', 'ThorPermitFlow.diagnostics', 'ThorPermitFlow.lowering', 'ThorPermitFlow.promoted',
          'ThorPermitSession.invalidated', 'ThorPermitSession.owner', 'ThorPermitSession.view',
          'ThorPermitSession.continued', 'ThorPermitSession.across', 'ThorPermitGraph.interfaceSame',
          'ThorPermitGraph.decision', 'ThorPermitGraph.purePath', 'ThorPermitGraph.effects',
          'ThorPermitProgram.mandatory', 'ThorPermitProgram.accepted', 'ThorPermitProgram.composition',
          'ThorPermitProgram.borrowed', 'ThorPermitProgram.handoff',
          'ThorStageDemand.policy', 'ThorStageDemand.mandatory', 'ThorStageDemand.ordinary',
          'ThorStageDemand.prepared', 'ThorStagePlan.order', 'ThorStagePlan.skipped',
          'ThorStagePlan.chosen', 'ThorStagePlan.prediction', 'ThorStagePlan.fixedChoice',
          'ThorStageSnapshot.slice', 'ThorStageSnapshot.serialized',
          'ThorStageSnapshot.frozen', 'ThorStageMaterial.restore', 'ThorStageMaterial.fresh',
          'ThorStageMaterial.independent', 'ThorStageMaterial.survives', 'ThorStageMaterial.materialized',
          'ThorStageExecute.clear', 'ThorStageExecute.captured', 'ThorStageExecute.pending',
          'ThorStageExecute.noRetry', 'ThorStageExecute.forced', 'ThorStageCache.dependencies',
          'ThorStageCache.origin', 'ThorStageCache.invalidated', 'ThorStageCache.avoids',
          'ThorStageCache.replay', 'ThorStageSchedule.correct', 'ThorStageSchedule.replay',
          'ThorStageSchedule.positions', 'ThorStageProgram.mandatory', 'ThorStageProgram.admission',
          'ThorStageProgram.composition', 'ThorStageProgram.delivered', 'ThorStageProgram.failure',
          'ThorStageProgram.retimed',
          'ThorHelperEffects.usable', 'ThorHelperEffects.transfer', 'ThorHelperEffects.compiled',
          'ThorHelperText.aligned', 'ThorHelperText.width_law', 'ThorHelperText.exact_size',
          'ThorHelperFormat.interpolation', 'ThorHelperFormat.captured',
          'ThorHelperCollect.comprehension', 'ThorHelperCollect.dictionary', 'ThorHelperCollect.failure',
          'ThorHelperInteger.exact', 'ThorHelperInteger.bitwise', 'ThorHelperRatio.exact',
          'ThorHelperRatio.rounded', 'ThorHelperWorkers.execution', 'ThorHelperWorkers.isolated',
          'ThorHelperWorkers.actions', 'ThorHelperWorkers.disjoint', 'ThorHelperWorkers.retired',
          'ThorHelperCode.serial', 'ThorHelperCode.emitted', 'ThorHelperCode.link',
          'ThorHelperProgram.composition', 'ThorHelperProgram.replay', 'ThorHelperProgram.stored',
          'ThorProjectConfig.selection', 'ThorProjectChoice.branches', 'ThorProjectChoice.reservations',
          'ThorProjectPaths.relative', 'ThorProjectPaths.destination', 'ThorProjectGraph.exact_closure',
          'ThorProjectGraph.once', 'ThorProjectGraph.cycle', 'ThorProjectUnits.included',
          'ThorProjectUnits.dependency', 'ThorProjectScope.interface', 'ThorProjectScope.covers',
          'ThorProjectScope.no_reexport', 'ThorProjectBindings.binding', 'ThorProjectBindings.conflict',
          'ThorProjectBindings.selected', 'ThorProjectBindings.public_import', 'ThorProjectLink.decision',
          'ThorProjectLink.rejection', 'ThorProjectLink.complete_api', 'ThorProjectLink.acyclic',
          'ThorProjectLink.supplied', 'ThorProjectProgram.discovery', 'ThorProjectProgram.admission',
          'ThorProjectProgram.origin', 'ThorProjectProgram.composition', 'ThorProjectProgram.replay',
          'ThorSteps.simulation', 'ThorSteps.unique', 'ThorSteps.unbounded',
          'ThorStructured.checked', 'ThorStructured.package_checked', 'ThorCalls.every_edge', 'ThorFrames.recursion',
          'ThorCallInput.checked', 'ThorCallInput.package_checked',
          'ThorLive.installs', 'ThorLive.permitted', 'ThorHandoff.transferred', 'ThorHandoff.allocation',
          'ThorLifetime.enter', 'ThorLifetime.resume', 'ThorLifetime.roundtrip', 'ThorLifetime.simulate',
          'ThorLifetime.no_remainder', 'ThorUnwind.deferred', 'ThorUnwind.rollback',
          'ThorOwnerInput.checked', 'ThorOwnerInput.package_checked',
          'ThorDuties.exact_path', 'ThorChecks.allocation_free', 'ThorStatic.decision',
          'ThorStatic.at_call', 'ThorStatic.preserved', 'ThorStaticInput.refused',
          'ThorStaticInput.checked', 'ThorStaticInput.package_checked', 'ThorCheckedFn.same_input',
          'ThorFresh.replay', 'ThorFresh.separate', 'ThorFresh.no_retry', 'ThorReuse.observed',
          'ThorReuse.warm', 'ThorReuse.interleaved', 'ThorReuse.restored',
          'ThorRunOutput.selected_once', 'ThorRunInput.serialized', 'ThorRunInput.checked',
          'ThorRunPackage.package_checked',
          'ThorProgram.certify', 'ThorEvaluation.direct', 'ThorEvaluation.generated', 'ThorEvaluation.package',
          'ThorHeap.moved', 'ThorHeap.relocated', 'ThorHeap.preserve',
          'ThorEval.evaluate', 'ThorEval.warm', 'ThorEval.fresh', 'ThorLibrary.unique', 'ThorLibrary.qualify', 'ThorFlow.guard', 'ThorFlow.body',
          'ThorWorkspace.inventory', 'ThorWorkspace.names', 'ThorWorkspace.project', 'ThorCertificate.complete', 'ThorCertificate.expansions', 'ThorCertificate.tail_operands', 'ThorCertificate.preserve',
          'ThorLink.aliases', 'ThorLink.specialize', 'ThorLink.calls', 'ThorLink.safety', 'ThorLink.certify', 'ThorLink.project',
          'ThorSyntax.exactly_one', 'ThorSyntax.original', 'ThorSyntax.power_chain', 'ThorSyntax.left_chain',
          'ThorSyntax.precedence', 'ThorSyntax.all_lines', 'ThorSyntax.exclusion',
          'ThorNames.initializer', 'ThorNames.shadow', 'ThorNames.ambiguity', 'ThorNames.fresh',
          'ThorNames.resolved', 'ThorNames.references',
          'ThorIdentity.preserved','ThorIdentity.aliases','ThorIdentity.nominal','ThorIdentity.specialize',
          'ThorIdentity.outer_layout', 'ThorIdentity.outer_parameters', 'ThorIdentity.field_names','ThorIdentity.empty_aliases','ThorDispatch.unique',
          'ThorDispatch.identity','ThorDispatch.no_duplicate','ThorDispatch.ordered_tail',
          'ThorIdentity.canonical_once', 'ThorIdentity.index_identity','ThorIdentity.capacity_identity',
          'ThorIdentity.recursive_header','ThorIdentity.promotion', 'ThorDispatch.positional_signature',
          'ThorDispatch.selected_instances','ThorDispatch.query_exact','ThorDispatch.preserve_fields',
          'ThorDispatch.single_result','ThorDispatch.no_result','ThorDispatch.packed','ThorFlow.unevaluated_witness','ThorDispatch.instantiated_callback',
          'ThorDispatch.resolved_call','ThorDispatch.determined','ThorDispatch.minimum',
          'ThorDispatch.ranked_literal','ThorDispatch.ranked_resolution','ThorAccess.write_allowed','ThorText.copies_size','ThorText.twice',
          'ThorText.binary_exact','ThorText.quota','ThorText.checked','ThorText.preserved',
          'ThorInterfaces.recorded', 'ThorInterfaces.cut', 'ThorHelpers.normalized', 'ThorHelpers.loop_type',
          'ThorHelpers.last_slot', 'ThorHelpers.isolated', 'ThorHelpers.format', 'ThorHelpers.transfer_builder',
          'ThorCollections.map_order', 'ThorCollections.pieces', 'ThorCollections.short', 'ThorCollections.sorted',
          'ThorCollections.zip', 'ThorCollections.shortest', 'ThorCollections.topology', 'ThorCollections.alias',
          'ThorCollections.scoped_arena', 'ThorCollections.hash_chunks', 'ThorCollections.status',
          'ThorForeign.checked', 'ThorForeign.inside_frame', 'ThorForeign.guarded', 'ThorForeign.split_path',
          'ThorSchedule.progress', 'ThorSchedule.terminates', 'ThorSchedule.drain',
          'ThorSchedule.replay_sound', 'ThorSchedule.scheduled', 'ThorSchedule.outputs',
          'ThorMailbox.progress', 'ThorMailbox.deliver', 'ThorMailbox.cancel', 'ThorMailbox.vacant',
          'ThorMailbox.fifo', 'ThorServices.iteration', 'ThorServices.halt', 'ThorServices.numeric',
          'ThorServices.agrees', 'ThorServiceInput.checked', 'ThorServiceInput.package_checked',
          'ThorDelivery.delivery', 'ThorDelivery.unique_call', 'ThorDelivery.injective',
          'ThorServices.formatted', 'ThorPipeline.result', 'ThorPipeline.composed',
          'ThorIndexPlan.shipped', 'ThorIndexPlan.implementation', 'ThorIndex.compose',
          'ThorIndex.last', 'ThorIndexBytes.pilot', 'ThorIndexDecode.exact_source',
          'ThorIndexBridge.decoded', 'ThorIndexBridge.package_model',
          'ThorIndexBridge.actual_guard', 'ThorIndexBridge.guard_spelling',
          'ThorIndexSource.total', 'ThorIndexSource.same_image', 'ThorIndexSource.independent',
          'ThorIndexRoute.installed', 'ThorIndexRoute.anchored', 'ThorIndexRoute.projected_packet',
          'ThorIndexRoute.agree', 'ThorIndexRoute.linked', 'ThorIndexOdin.inverse', 'ThorIndexOdin.semantics',
          'ThorIndexFrontend.installed_roles', 'ThorIndexRows.source', 'ThorIndexDispatch.enters',
          'ThorIndexDispatch.installed_path', 'ThorIndexDispatch.installed_helpers',
          'ThorIndexCache.installed_codec', 'ThorIndexCache.hit', 'ThorIndexArena.roundtrip',
          'ThorIndexProduction.closed', 'ThorIndexProduction.raw_erasure', 'ThorIndexProduction.composed',
          'ThorIndexExternal.same_input', 'ThorIndexProtocol.restored', 'ThorIndexProtocol.transport',
          'ThorIndexResolve.visible', 'ThorIndexResolve.dispatches', 'ThorIndexState.emitted',
          'ThorIndexPublish.retry', 'ThorIndexPublish.delivered',
          'ThorIndexReplay.replay_hit', 'ThorIndexReplay.same', 'ThorIndexReplay.retry',
          'ThorIndexProgram.scheduled', 'ThorIndexProgram.nested_key', 'ThorIndexProgram.unsigned_capture',
          'ThorIndexExpressions.installed', 'ThorIndexExpressions.preserves', 'ThorIndexExpressions.writes',
          'ThorIndexExpressions.nested', 'ThorIndexGeneral.resolution', 'ThorIndexGeneral.captures',
          'ThorIndexGeneral.accepted', 'ThorIndexGeneral.alternate', 'ThorIndexGeneral.delivered',
          'ThorIndexRendering.spelling', 'ThorIndexRendering.optimized', 'ThorIndexRendering.exact',
          'ThorIndexRendering.installed', 'ThorIndexRendering.unsigned_route',
          'ThorIndexStorage.machine', 'ThorIndexStorage.limit', 'ThorIndexStorage.exact_length',
          'ThorIndexStorage.access', 'ThorIndexStorage.byte_read', 'ThorIndexStorage.bypass',
          'ThorIndexStorage.early_failure', 'ThorIndexStorage.address_failure',
          'ThorExprScope.scopes', 'ThorExprScope.source', 'ThorExprScope.order', 'ThorExprScope.distinct',
          'ThorExprCapture.environment', 'ThorExprCapture.simultaneous', 'ThorExprNative.installed',
          'ThorExprNative.firstNode', 'ThorExprNative.layoutOf', 'ThorExprNative.exact',
          'ThorExprEmission.partition', 'ThorExprEmission.complete', 'ThorExprEmission.passing',
          'ThorExprComposition.context', 'ThorExprComposition.storesInOrder', 'ThorExprComposition.bodies',
          'ThorExprTree.inverse', 'ThorExprTree.continuation', 'ThorExprTree.assignment',
          'ThorExprReplay.checked', 'ThorExprReplay.changed', 'ThorExprDelivery.cache', 'ThorExprDelivery.delivered',
          'ThorIndexDelivery.pilot', 'ThorIndexDelivery.changed', 'ThorIndexDelivery.handoff',
          'ThorIndexDelivery.preserves', 'ThorIndexDelivery.all_paths', 'ThorIndexDelivery.exact_pair',
          'ThorWhole.sequence', 'ThorWhole.program', 'ThorWhole.preservation',
          'ThorWhole.sound', 'ThorWhole.consistent', 'ThorWhole.changed',
          'ThorTrace.keys', 'ThorTrace.off', 'ThorTrace.once', 'ThorNames.unchanged',
          'ThorWorkers.lifecycle', 'ThorWorkers.completion', 'ThorWorkers.in_order',
          'ThorLibrary.slice_finish','ThorLibrary.status_once','ThorLibrary.comparator_default',
          'ThorLibrary.explicit_replaces','ThorLibrary.default_once','ThorLibrary.numeric_access','ThorLibrary.subscript_once','ThorLibrary.subscript')),
        (('ThorScalar','ThorScalarNative','ThorScalarExecution','ThorScalarRust','ThorScalarDelivery','ThorScalarDriver'),
         ('ThorScalar.exact_read','ThorScalarNative.recognized','ThorScalarNative.checked',
          'ThorScalarRust.installed','ThorScalarRust.compiled','ThorScalarExecution.execution',
          'ThorScalarDelivery.ordinary_build','ThorScalarDelivery.independent',
          'ThorScalarDriver.selected','ThorScalarDriver.production')),
        (('ThorSyntaxEvents','ThorSyntaxCodec','ThorSyntaxPacket','ThorSyntaxInput','ThorSyntaxPacking'),
         ('ThorSyntaxEvents.resume','ThorSyntaxCodec.ordered','ThorSyntaxPacket.both',
          'ThorSyntaxInput.installed','ThorSyntaxInput.exactChildren','ThorSyntaxInput.spelling',
          'ThorSyntaxInput.fromGrammar','ThorSyntaxInput.characterization',
          'ThorSyntaxPacking.preserved','ThorSyntaxPacking.within','ThorSyntaxPacking.noCompaction',
          'ThorSyntaxPacking.installed','ThorSyntaxPacking.delivered')),
        (('ThorSemanticScope','ThorSemanticCalls','ThorSemanticLayout',
          'ThorSemanticSites','ThorSemanticArithmetic','ThorParsedPure','ThorSemanticEffects','ThorSemanticContract',
          'ThorSemanticProgram','ThorSemanticBoundary'),
         ('ThorSemanticScope.active','ThorSemanticScope.disabled','ThorSemanticScope.cached',
          'ThorSemanticCalls.source','ThorSemanticCalls.calls','ThorSemanticCalls.reachable',
          'ThorSemanticLayout.same','ThorSemanticLayout.declared','ThorSemanticLayout.resultAt',
          'ThorSemanticSites.exactWrite','ThorSemanticEffects.allExits','ThorSemanticContract.bothSides',
          'ThorSemanticContract.caller','ThorSemanticProgram.checkedCall','ThorSemanticProgram.mandatory',
          'ThorSemanticProgram.dischargedOnReturn','ThorSemanticProgram.implemented','ThorSemanticProgram.reviewed',
          'ThorSemanticBoundary.sameFile','ThorSemanticBoundary.exact','ThorSemanticBoundary.result','ThorSemanticBoundary.comparison')),
        (('ThorRenderPlan','ThorRenderSteps','ThorRenderBindings','ThorRenderHost','ThorRenderExecution','ThorRenderBoundary'),
         ('ThorRenderPlan.ordered','ThorRenderPlan.unique','ThorRenderSteps.compiled',
          'ThorRenderSteps.stop','ThorRenderSteps.fallback','ThorRenderSteps.composition',
          'ThorRenderBindings.restored','ThorRenderBindings.ordered','ThorRenderBindings.atomic',
          'ThorRenderBindings.producer','ThorRenderHost.project','ThorRenderHost.helpers',
          'ThorRenderHost.separated','ThorRenderExecution.preserved','ThorRenderExecution.writes',
          'ThorRenderExecution.workers','ThorRenderBoundary.installed','ThorRenderBoundary.transformation',
          'ThorRenderBoundary.active','ThorRenderBoundary.admitted','ThorRenderBoundary.rejected',
          'ThorRenderBoundary.closed','ThorRenderBoundary.ordinary')),
        (('ThorPrintPlan','ThorPrintCuts','ThorPrintOrigins','ThorPrintSplice','ThorPrintSyntax','ThorPrintNames','ThorPrintExecution','ThorPrintBoundary'),
         ('ThorPrintPlan.consumed','ThorPrintPlan.interior','ThorPrintCuts.sum',
          'ThorPrintCuts.retained','ThorPrintCuts.replacement','ThorPrintCuts.following',
          'ThorPrintCuts.partitioned','ThorPrintCuts.corresponds','ThorPrintCuts.ordered',
          'ThorPrintCuts.bounds','ThorPrintOrigins.unchanged','ThorPrintOrigins.annotated',
          'ThorPrintOrigins.partition','ThorPrintOrigins.soundRow','ThorPrintOrigins.copied',
          'ThorPrintOrigins.origin','ThorPrintOrigins.outside','ThorPrintOrigins.packed',
          'ThorPrintOrigins.coverage','ThorPrintSplice.limit','ThorPrintSplice.count',
          'ThorPrintSplice.before','ThorPrintSplice.after','ThorPrintSplice.retain',
          'ThorPrintSyntax.complete','ThorPrintSyntax.precedence','ThorPrintSyntax.operand',
          'ThorPrintSyntax.roundtrip','ThorPrintSyntax.explicit','ThorPrintSyntax.inferred',
          'ThorPrintNames.recovered','ThorPrintNames.linked','ThorPrintNames.offsets',
          'ThorPrintNames.record','ThorPrintNames.privateFile','ThorPrintNames.reflected',
          'ThorPrintNames.absent','ThorPrintNames.generated','ThorPrintExecution.step',
          'ThorPrintExecution.decoded','ThorPrintExecution.grouped','ThorPrintExecution.execution',
          'ThorPrintBoundary.installed','ThorPrintBoundary.file','ThorPrintBoundary.projectRead',
          'ThorPrintBoundary.unique','ThorPrintBoundary.retained','ThorPrintBoundary.extracted',
          'ThorPrintBoundary.typed','ThorPrintBoundary.execution','ThorPrintBoundary.edited')),
        (('ThorShipPlan','ThorShipReads','ThorShipStore','ThorShipInput','ThorShipPublish','ThorShipCall','ThorShipRecords','ThorShipSupport','ThorShipBoundary'),
         ('ThorShipPlan.action','ThorShipPlan.autoOutput','ThorShipReads.chain',
          'ThorShipReads.observed','ThorShipReads.invalid','ThorShipReads.agreement',
          'ThorShipReads.exactReads','ThorShipReads.replay','ThorShipReads.usable',
          'ThorShipReads.bound','ThorShipStore.lookup','ThorShipStore.removeSound',
          'ThorShipStore.push','ThorShipStore.transition','ThorShipStore.history',
          'ThorShipStore.checked','ThorShipStore.hit','ThorShipStore.fresh',
          'ThorShipStore.mismatch','ThorShipStore.warm','ThorShipInput.defaultTarget',
          'ThorShipInput.conflict','ThorShipInput.policy','ThorShipInput.gather',
          'ThorShipInput.bytes','ThorShipInput.listing','ThorShipInput.membership',
          'ThorShipInput.closure','ThorShipPublish.retrieve','ThorShipPublish.installed',
          'ThorShipPublish.exact','ThorShipPublish.available','ThorShipPublish.nested',
          'ThorShipPublish.leftover','ThorShipPublish.product','ThorShipPublish.auxiliary',
          'ThorShipCall.installed','ThorShipCall.routed','ThorShipCall.handoff',
          'ThorShipCall.noBackend','ThorShipCall.outputPolicy','ThorShipCall.preserves',
          'ThorShipCall.tool','ThorShipRecords.delimiter','ThorShipRecords.separated',
          'ThorShipRecords.packet','ThorShipRecords.restored','ThorShipRecords.bindings',
          'ThorShipRecords.collection','ThorShipSupport.contents','ThorShipSupport.materialized',
          'ThorShipSupport.initialization','ThorShipBoundary.sequence','ThorShipBoundary.read',
          'ThorShipBoundary.cold','ThorShipBoundary.delivered','ThorShipBoundary.enters')),
        (('ThorJoinPlan','ThorJoinEntry','ThorJoinDriver','ThorJoinPilot','ThorJoinShared','ThorJoinRetry','ThorJoinCompanions','ThorJoinBoundary'),
         ('ThorJoinPlan.unique','ThorJoinPlan.dispatch','ThorJoinPlan.exhaust',
          'ThorJoinEntry.installed','ThorJoinEntry.operand','ThorJoinEntry.separator',
          'ThorJoinEntry.isolated','ThorJoinEntry.required','ThorJoinEntry.accounted',
          'ThorJoinDriver.failure','ThorJoinDriver.decline','ThorJoinDriver.restricted',
          'ThorJoinDriver.casesOfSuccess','ThorJoinDriver.reaches','ThorJoinDriver.stop',
          'ThorJoinDriver.invocation','ThorJoinPilot.roundtrip','ThorJoinPilot.handoff',
          'ThorJoinPilot.joins','ThorJoinPilot.production','ThorJoinPilot.missing',
          'ThorJoinPilot.ordinaryFile','ThorJoinShared.identical','ThorJoinShared.same',
          'ThorJoinShared.reuse','ThorJoinShared.checked','ThorJoinRetry.blocked',
          'ThorJoinRetry.terminal','ThorJoinRetry.preserved','ThorJoinRetry.consumer',
          'ThorJoinCompanions.injective','ThorJoinCompanions.exact','ThorJoinCompanions.accepted',
          'ThorJoinCompanions.covered','ThorJoinCompanions.recheck','ThorJoinCompanions.edited',
          'ThorJoinBoundary.administrative','ThorJoinBoundary.ast','ThorJoinBoundary.action',
          'ThorJoinBoundary.shared','ThorJoinBoundary.behavior','ThorJoinBoundary.composition')),
        (('ThorSharedOutput','ThorSharedRender','ThorSharedRoute','ThorSharedPilot'),
         ('ThorSemanticArithmetic.connected','ThorSharedOutput.exact','ThorSharedOutput.preserves',
          'ThorSharedRender.ordered','ThorSharedRender.independent','ThorSharedRender.printed',
          'ThorSharedRoute.arguments','ThorSharedRoute.snapshot','ThorSharedRoute.issued',
          'ThorSharedRoute.consumed','ThorSharedRoute.available','ThorSharedRoute.transfer',
          'ThorSharedPilot.edits','ThorSharedPilot.ordinary','ThorSharedPilot.observation',
          'ThorSharedPilot.replayed','ThorSharedPilot.correct','ThorSharedPilot.replay_iff')),
        (('ThorFamilyLex','ThorFamilyPlan','ThorFamilyDispatch','ThorFamilyApply','ThorFamily','ThorFamilyPacket'),
         ('ThorFamilyLex.scanned','ThorFamilyPlan.resolved','ThorFamilyPlan.planned',
          'ThorFamilyPlan.enough','ThorFamilyDispatch.ordered','ThorFamilyApply.bodyEdits',
          'ThorFamilyApply.rendered','ThorFamily.edits','ThorFamily.ordinary','ThorFamily.correct',
          'ThorFamily.replay_iff','ThorFamily.bridge','ThorFamily.transfer',
          'ThorFamilyPacket.identifier','ThorFamilyPacket.dispatched','ThorFamilyPacket.agreement',
          'ThorFamilyPacket.correct')),
        (('ThorFamilyWords','ThorFamilyTokens','ThorFamilyBody','ThorFamilyParse',
          'ThorFamilySyntax','ThorFamilyRows','ThorFamilyMarks','ThorFamilyGaps','ThorFamilyWire',
          'ThorFamilyDetails','ThorFamilyValid','ThorFamilyReader','ThorFamilyCatalog',
          'ThorFamilyDeclarations','ThorFamilyFrontend'),
         ('ThorFamilyParse.parsed','ThorFamilyWire.parsed','ThorFamilyValid.valid',
          'ThorFamilyReader.total','ThorFamilyReader.cached','ThorFamilyReader.project',
          'ThorFamilyDeclarations.read','ThorFamilyFrontend.equivalent','ThorFamilyFrontend.correct')),
        (('ThorFamilyRoles','ThorFamilyScope','ThorFamilyLookup','ThorFamilyRegistry',
          'ThorFamilyLocals','ThorFamilySignature','ThorFamilyBindings','ThorFamilyUnique',
          'ThorFamilyRead','ThorFamilyUses','ThorFamilyChain','ThorFamilyChildren',
          'ThorFamilySelection','ThorFamilyProject','ThorFamilyAttribute','ThorFamilyNames',
          'ThorFamilyTargets','ThorFamilyShadow','ThorFamilySites','ThorFamilyResolution',
          'ThorFamilyAnswers','ThorFamilySchedule'),
         ('ThorFamilySignature.roleLinks','ThorFamilyBindings.registered','ThorFamilyChain.recover',
          'ThorFamilySelection.opened','ThorFamilyTargets.complete','ThorFamilyAnswers.complete',
          'ThorFamilySchedule.exactTrace','ThorFamilySchedule.both','ThorFamilyTargets.count',
          'ThorFamilySites.aligned','ThorFamilyResolution.equivalent','ThorFamilyResolution.correct')),
        (('ThorFamilyFormals','ThorFamilyWorld','ThorFamilyOperands','ThorFamilyArithmetic',
          'ThorFamilyLocalTrace','ThorFamilyTraversal','ThorFamilyReach','ThorFamilyGraph','ThorFamilyReport'),
         ('ThorFamilyFormals.read','ThorFamilyWorld.built','ThorFamilyArithmetic.rhs',
          'ThorFamilyLocalTrace.localRow','ThorFamilyTraversal.block','ThorFamilyTraversal.run',
          'ThorFamilyReach.budget','ThorFamilyReach.reachable','ThorFamilyGraph.discovered',
          'ThorFamilyGraph.table','ThorFamilyGraph.derive','ThorFamilyGraph.equivalent',
          'ThorFamilyGraph.correct','ThorFamilyReport.witnessed')),
        (('ThorFamilyAncestry','ThorFamilyBodyFilter','ThorFamilyProcedures',
          'ThorFamilyReferences','ThorFamilyLinks','ThorFamilyCoherence'),
         ('ThorFamilyAncestry.scan','ThorFamilyBodyFilter.isolated','ThorFamilyProcedures.owners',
          'ThorFamilyProcedures.edges','ThorFamilyProcedures.mainEdges','ThorFamilyReferences.answer',
          'ThorFamilyReferences.inside','ThorFamilyLinks.scalar','ThorFamilyLinks.empty',
          'ThorFamilyCoherence.exactRun','ThorFamilyCoherence.holds','ThorFamilyCoherence.verified',
          'ThorFamilyCoherence.unique','ThorFamilyCoherence.derive','ThorFamilyCoherence.equivalent',
          'ThorFamilyCoherence.correct')),
        (('ThorFamilyReviewRoles','ThorFamilyReviewSites','ThorFamilyRequests',
          'ThorFamilyReviewChain','ThorFamilyReviewBody','ThorFamilyReview','ThorFamilyFull'),
         ('ThorFamilyReviewRoles.resolved','ThorFamilyReviewSites.unmarked',
          'ThorFamilyReviewSites.destinations','ThorFamilyRequests.mainKeyword',
          'ThorFamilyRequests.exactList','ThorFamilyReviewChain.coverage','ThorFamilyReviewChain.rejectCall',
          'ThorFamilyReviewBody.accounted','ThorFamilyReviewBody.immutable',
          'ThorFamilyReviewBody.projected','ThorFamilyReviewBody.legal','ThorFamilyReviewBody.closed',
          'ThorFamilyReviewBody.accepted','ThorFamilyReview.each','ThorFamilyReview.success',
          'ThorFamilyReview.fromBytes','ThorFamilyReview.body','ThorFamilyReview.gated',
          'ThorFamilyFull.tree','ThorFamilyFull.matchesPlan','ThorFamilyFull.sameBuild',
          'ThorFamilyFull.transfer',
          'ThorFamilyFull.correct','ThorFamilyFull.replay_iff','ThorFamilyFull.sameReplay')),
        (('ThorHandoffPrefix','ThorHandoffProgram','ThorHandoffRust','ThorHandoffAgreement',
          'ThorHandoffNative','ThorHandoffInstalled','ThorHandoffFiles'),
         ('ThorHandoffPrefix.fresh','ThorHandoffProgram.recognized','ThorHandoffInstalled.emitter',
          'ThorHandoffAgreement.active','ThorHandoffAgreement.sound','ThorHandoffAgreement.correspondence',
          'ThorHandoffAgreement.enforced','ThorHandoffAgreement.preserves',
          'ThorHandoffNative.selected','ThorHandoffNative.checked','ThorHandoffNative.first',
          'ThorHandoffNative.production','ThorHandoffNative.retries','ThorHandoffInstalled.unique',
          'ThorHandoffInstalled.installedPrograms','ThorHandoffFiles.inputs_iff',
          'ThorHandoffFiles.inventory_iff','ThorHandoffFiles.launch_iff',
          'ThorHandoffFiles.remaining','ThorHandoffFiles.discovered','ThorHandoffFiles.attempt_iff',
          'ThorHandoffFiles.directory')),
        (('ThorGrammarTables','ThorGrammarCoverage','ThorGrammarProject',
          'ThorGrammarSource','ThorGrammarClosure'),
         ('ThorGrammarCoverage.total','ThorGrammarCoverage.caseRules','ThorGrammarCoverage.routes',
          'ThorGrammarProject.interaction','ThorGrammarProject.choices','ThorGrammarSource.reader',
          'ThorGrammarClosure.complete','ThorGrammarClosure.wholeFile','ThorGrammarClosure.files',
          'ThorGrammarClosure.packet','ThorGrammarClosure.bytes')),
        (('ThorCompositeStorage','ThorCompositeProject','ThorCompositeStage','ThorCompositePrint',
          'ThorCompositeMachine','ThorCompositeSelection','ThorCompositeAssembly',
          'ThorCompositeBehavior','ThorCompositeClients','ThorCompositeEvidence','ThorCompositePublication',
          'ThorCompositeDelivery'),
         ('ThorCompositeStorage.stores','ThorCompositeProject.installed','ThorCompositeStage.replay',
          'ThorCompositePrint.bytes','ThorCompositeMachine.allLevels','ThorCompositeSelection.covered',
          'ThorCompositeAssembly.assembly','ThorCompositeBehavior.correct','ThorCompositeBehavior.composition',
          'ThorCompositeBehavior.rejection','ThorCompositeBehavior.reuse','ThorCompositeClients.declaration',
          'ThorCompositeEvidence.whole','ThorCompositePublication.delivered','ThorCompositePublication.located',
          'ThorCompositeDelivery.admission','ThorCompositeDelivery.strict')),
        (('ThorOccurrenceRoles','ThorOccurrenceScope','ThorOccurrenceChoice',
          'ThorOccurrenceProject','ThorOccurrenceReceipt'),
         ('ThorOccurrenceRoles.located','ThorOccurrenceRoles.infixCoverage',
          'ThorOccurrenceRoles.parserTable','ThorOccurrenceScope.partition',
          'ThorOccurrenceChoice.first','ThorOccurrenceChoice.disabledSuffix',
          'ThorOccurrenceProject.allFiles','ThorOccurrenceProject.comment',
          'ThorOccurrenceReceipt.indexed','ThorOccurrenceReceipt.occurrence',
          'ThorOccurrenceReceipt.onlyLive','ThorOccurrenceReceipt.admitted')),
        (('ThorParsedTree','ThorParsedBodies','ThorParsedPlan','ThorParsedEval',
          'ThorParsedOrder','ThorParsedLocal','ThorParsedProgram'),
         ('ThorParsedTree.parsed','ThorParsedTree.unique','ThorParsedBodies.declaration',
          'ThorParsedBodies.complete','ThorParsedPlan.exhaustive','ThorParsedPlan.recovered',
          'ThorParsedEval.source','ThorParsedOrder.ternary','ThorParsedOrder.short',
          'ThorParsedOrder.methodCall','ThorParsedOrder.subscript','ThorParsedOrder.transport',
          'ThorParsedLocal.parts','ThorParsedLocal.abrupt','ThorParsedLocal.initializers',
          'ThorParsedProgram.expression','ThorParsedProgram.procedure')),
        (('ThorParsedIndex','ThorParsedResolve','ThorParsedBindings','ThorParsedOverloads',
          'ThorParsedGraph','ThorParsedTrace','ThorParsedTypes','ThorParsedTargets','ThorParsedFit'),
         ('ThorParsedIndex.projects','ThorParsedIndex.origin','ThorParsedResolve.addressed',
          'ThorParsedBindings.registered','ThorParsedOverloads.selected','ThorParsedOverloads.tie',
          'ThorParsedGraph.exact','ThorParsedGraph.body','ThorParsedTrace.reference',
          'ThorParsedTypes.distinct','ThorParsedTypes.results','ThorParsedTypes.defaults',
          'ThorParsedTargets.origin','ThorParsedFit.call','ThorParsedFit.indirect','ThorParsedFit.replay')),
        (('ThorParsedChecks', 'ThorParsedSurface', 'ThorParsedPermission', 'ThorParsedTransfer',
          'ThorParsedReview', 'ThorParsedExits', 'ThorParsedMandatory'),
         ('ThorParsedChecks.imported', 'ThorParsedSurface.provenance', 'ThorParsedPermission.alias',
          'ThorParsedPermission.frozen', 'ThorParsedReview.mandatory', 'ThorParsedMandatory.admitted',
          'ThorParsedMandatory.allExits', 'ThorParsedMandatory.contracts',
          'ThorParsedMandatory.references', 'ThorParsedMandatory.reachable',
          'ThorParsedTransfer.verified', 'ThorParsedTransfer.continuations',
          'ThorParsedPermission.restricted', 'ThorParsedPermission.original',
          'ThorParsedPermission.everyWrite', 'ThorParsedChecks.source', 'ThorParsedReview.complete',
          'ThorParsedExits.unique')),
        (('ThorParsedConstant', 'ThorParsedTerms', 'ThorParsedJobs',
          'ThorParsedDemand', 'ThorParsedHost', 'ThorParsedMaterial'),
         ('ThorParsedPure.returned', 'ThorParsedConstant.closed', 'ThorParsedJobs.dependencies',
          'ThorParsedJobs.distinct', 'ThorParsedDemand.instanceAt', 'ThorParsedDemand.ordered',
          'ThorParsedHost.program', 'ThorParsedHost.stop', 'ThorParsedMaterial.available',
          'ThorParsedTerms.resolved', 'ThorParsedTerms.short', 'ThorParsedDemand.skipped',
          'ThorParsedDemand.both', 'ThorParsedHost.forced', 'ThorParsedConstant.branch')),
        (('ThorParsedFrame', 'ThorParsedHeap', 'ThorParsedAllocation', 'ThorParsedStorage'),
         ('ThorParsedFrame.field', 'ThorParsedFrame.input', 'ThorParsedFrame.project',
          'ThorParsedHeap.subview', 'ThorParsedHeap.cell', 'ThorParsedHeap.replaced',
          'ThorParsedHeap.failed', 'ThorParsedAllocation.entered', 'ThorParsedStorage.same',
          'ThorParsedStorage.constructor', 'ThorParsedStorage.exit', 'ThorParsedStorage.notOwner',
          'ThorParsedStorage.destroyed', 'ThorParsedHeap.operation', 'ThorParsedHeap.saved')),
        (('ThorParsedOperand', 'ThorParsedWrite', 'ThorParsedControl', 'ThorParsedRegion'),
         ('ThorParsedOperand.selected', 'ThorParsedWrite.installed', 'ThorParsedWrite.localScope',
          'ThorParsedControl.suffix', 'ThorParsedRegion.pending', 'ThorParsedRegion.nested')),
        (('ThorParsedLift', 'ThorParsedCalls', 'ThorParsedClosed', 'ThorParsedBlueprint', 'ThorParsedLink',
          'ThorParsedInvocation', 'ThorParsedDispatch'),
         ('ThorParsedLift.keeps', 'ThorParsedCalls.executable', 'ThorParsedCalls.origin',
          'ThorParsedClosed.incoming', 'ThorParsedClosed.reaches', 'ThorParsedLink.complete',
          'ThorParsedLink.replay', 'ThorParsedLink.checked', 'ThorParsedLink.specialization',
          'ThorParsedInvocation.linked', 'ThorParsedInvocation.agreement',
          'ThorParsedInvocation.allDepths', 'ThorParsedDispatch.destination',
          'ThorParsedDispatch.callback', 'ThorParsedDispatch.nilTrap')),
        (('ThorParsedLibrary', 'ThorParsedCompute', 'ThorParsedHelpers'),
         ('ThorParsedLibrary.same', 'ThorParsedLibrary.publication', 'ThorParsedLibrary.ordered',
          'ThorParsedHelpers.generated', 'ThorParsedHelpers.owned')),
        (('ThorParsedSpans', 'ThorParsedPublication'),
         ('ThorParsedSpans.span', 'ThorParsedPublication.only', 'ThorParsedPublication.required',
          'ThorParsedPublication.reproducible')),
        (('ThorParsedRecipe', 'ThorParsedReadback', 'ThorParsedPayload'),
         ('ThorParsedBlueprint.retains', 'ThorParsedRecipe.keys', 'ThorParsedRecipe.assembly',
          'ThorParsedReadback.fresh', 'ThorParsedReadback.execution', 'ThorParsedPayload.exactBytes',
          'ThorParsedPayload.value')),
        (('ThorParsedDelivery', 'ThorParsedBehavior', 'ThorParsedFast', 'ThorParsedTotal'),
         ('ThorParsedDelivery.independent', 'ThorParsedDelivery.rejected',
          'ThorParsedDelivery.installed', 'ThorParsedBehavior.project', 'ThorParsedFast.decision',
          'ThorParsedTotal.decision', 'ThorParsedTotal.Payload.decision',
          'ThorParsedTotal.composition', 'ThorParsedPermission.arrayWrite',
          'ThorParsedPermission.otherIndex')),
        (('ThorC1Input', 'ThorC1Files', 'ThorC1Bindings', 'ThorC1Driver'),
         ('ThorC1Input.effective', 'ThorC1Files.correspondence', 'ThorC1Bindings.checked',
          'ThorC1Bindings.graph', 'ThorC1Driver.delivered', 'ThorC1Driver.observed',
          'ThorC1Driver.composition', 'ThorC1Driver.fromRequest')),
        (('ThorC15Read', 'ThorC15Scan', 'ThorC15Parse', 'ThorC15Escape', 'ThorC15Digits',
          'ThorC15Cursor', 'ThorC15Scope', 'ThorC15Bind', 'ThorC15Index', 'ThorC15Lookup', 'ThorC15Driver',
          'ThorC1Comments', 'ThorC1Position', 'ThorC1Leading', 'ThorC1ScanBoundary'),
         ('ThorC15Driver.fromRequest', 'ThorC15Driver.linked', 'ThorC15Driver.decisions',
          'ThorC15Digits.correspondence', 'ThorC15Cursor.correspondence',
          'ThorC15Index.iterate', 'ThorC15Lookup.lookupExact',
          'ThorC15Bind.resolved',
          'ThorC1ScanBoundary.fromRequest', 'ThorC1ScanBoundary.file',
          'ThorC1ScanBoundary.requiresMode', 'ThorC1Leading.scanned',
          'ThorC1Position.position', 'ThorC1Comments.block')),
    ]
    language.check(correspondence.boundary.load(correspondence.boundary.CASES))
    models = tuple(dict.fromkeys(m for group, _ in groups for m in group))
    rules = check_semantics.read()
    definitions, linked = check_semantics.lean_names(rules)
    # Confirm all public index entries against the elaborated environment,
    # including auxiliary results that earn no translation credit.
    coverage = translation_coverage.inventory(rules)
    public = [n for n, row in coverage['theorems'].items() if not row['private']]
    claims = tuple(dict.fromkeys([c for _, group in groups for c in group] + linked + public))
    check_inventory(models, MODEL.parent.rglob('*.lean'))
    with replay.kernel(models) as (check, script):
        script.write_text(audit_script(models, claims, definitions, premises=coverage['theorems']), encoding='utf-8')
        rows = read_premises(check(str(script)), coverage['theorems'], models)
        data = correspondence.boundary.load(correspondence.LEDGER)
        index = premise_index(rows, data)
        correspondence.check_fields(rows['structure'], data['fields'])
        assumptions = translation_assumptions.audit(rows, data, coverage)
        assumptions['post'] = translation_post.kernel(rows['theorem'], coverage['rules'], frontend=True)
        if premises:
            # Only export candidates here. Approval of changed statements is separate.
            premises.write_text(json.dumps(dict(rows, signatures=index, assumptions=assumptions), ensure_ascii=False, indent=2)+'\n',
                                encoding='utf8')
        expected = correspondence.boundary.load(correspondence.SIGNATURES)
        if index != expected:
            sys.exit("Changed kernel signatures. Review --premises output before refreshing pins:\n" +
                     "\n".join(translation_coverage.changes(expected, index)))
        print(f"Checked premises of {len(rows['theorem'])} named theorems and "
              f"{len(rows['structure'])} structure constructors.")


def check_programs(exe):
    # Compare the complete verdict on the straight-line fragment. In
    # particular a conservative gap must never pass as a demonstrated fault.
    plans = lean('--fixtures').splitlines()
    if len({row.split('\t')[-1] for row in plans}) != 40 or len(plans) != 40:
        sys.exit('Expected 40 distinct plans from VetAccess.fixtures.')
    counts = Counter()
    cases = []
    expected = []
    for element in ('int', 'u8'):
        for row in plans:
            predicted, body = row.split('\t')
            if predicted not in ('safe', 'unsafe', 'undetermined'):
                sys.exit(f'Unknown model result {row!r}')
            program = f'''package main
main :: proc() {{
    x0 := make([]{element}, 4) or_panic
    x1 := make([]{element}, 4) or_panic
    {body.strip()}
}}
'''
            case = replay.extract(exe, program.encode('ascii'))
            verdict = case.verdict['verdict']
            if predicted != verdict:
                sys.exit(f'Lean predicted={predicted}, vet={verdict}\n{program}\n{case.verdict}')
            counts[verdict] += 1
            cases.append(case)
            expected.append(predicted == 'safe')
    # The original plan knows allocation identities. The second checker
    # reconstructs them independently from the syntax of the actual file.
    _, checked = replay.prove(cases)
    for case, want, (access, cleanup) in zip(cases, expected, checked, strict=True):
        if access != want or cleanup != want:
            sys.exit(f'Plan certified={want}, source access={access}, cleanup={cleanup}\n{case.term}')
    print(f'All {sum(counts.values())} three-way verdicts agree with Lean. {dict(counts)}')


def distinct_inputs(rows):
    # A repeated input with a different result is still a missing case.
    return len({row.rsplit(' ', 1)[0] for row in rows})


def check_contract(exe, source, program, row, marker, *, reason=(), highlight=None):
    """Only credit the expected contract error at the modeled operation.

    The generated fixtures are ASCII. Check the JSON primary diagnostic, not
    source snippets, related notes, later cleanup errors or arbitrary failures.
    """
    expected = row.split()[-1]
    source.write_text(program, encoding='ascii')
    run = subprocess.run([exe, 'check', source, '-file', '-json-errors',
                          '--output-dir', source.parent / 'out'],
                         capture_output=True, text=True, timeout=60)
    if expected not in ('true', 'false') or run.returncode != int(expected == 'false'):
        sys.exit(f'Contract disagreement {row}\n{program}\n{run.stderr}')
    if not run.returncode:
        return
    error = json.loads(run.stderr)['errors'][0]
    pos = error['pos']
    message = error['msgs'][0]
    line = program[:program.index(marker)].count('\n') + 1
    if (error['type'] != 'error' or not message.startswith('contract:')
            or (reason and not any(text in message for text in reason))
            or pos['line'] != line or Path(pos['file']).resolve() != source.resolve()
            or not 0 <= pos['offset'] < pos['end_offset'] <= len(program)
            or program[:pos['offset']].count('\n') + 1 != line
            or (highlight is not None and program[pos['offset']:pos['end_offset']] != highlight)):
        sys.exit(f'Wrong contract rejection {row}\n{program}\n{error}')


def check_ownership(exe):
    """Compare the normalized Lean loan model with ordinary contract checks."""
    rows = lean('--samples', model=MODEL.with_name('VetOwnership.lean')).splitlines()
    if len(rows) != 48 or distinct_inputs(rows) != 48:
        sys.exit('Expected 48 distinct ownership samples.')
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix='thor-ownership-') as tmp:
        source = Path(tmp, 'main.thor')
        for row in rows:
            i, old, incoming, later, release, expected = row.split()
            target = 'abc'[int(i)]
            permission = 'exclusive' if old == 'true' else 'read'
            access = 'exclusive' if incoming == 'true' else 'read'
            read = '_ = v[0]'
            change = f'visit({target})'
            cleanup = [f'delete({name})' for name in 'abc']
            if release == 'true':
                change += '\n    ' + cleanup.pop(int(i))
            order = [change, read] if later == 'true' else [read, change]
            actions = '\n    '.join(order + cleanup)
            program = f"""package main
@(contract={{.{permission}(x), .{permission}(y), .return_view(x, y)}})
pick :: proc(x, y: []int, left: bool) -> []int {{
    if left {{ return x }}
    return y
}}
@(contract={{.{access}(xs)}})
visit :: proc(xs: []int) {{ _ = xs[0] }}
main :: proc() {{
    a := make([]int, 2)
    b := make([]int, 2)
    c := make([]int, 2)
    v := pick(a, b, len(a) == 2)
    {actions}
}}
"""
            check_contract(exe, source, program, row, read, reason=('live owner',), highlight='v')
            counts[expected] += 1
    print(f'All {sum(counts.values())} ownership samples agree with Lean. {dict(counts)}')


def check_composition(exe):
    """Run only compiler checks, including cases Lean predicts must fail."""
    model = MODEL.with_name('VetOwnership.lean')
    fields = lean('--fields', model=model).splitlines()
    callbacks = lean('--callbacks', model=model).splitlines()
    projections = lean('--projections', model=model).splitlines()
    for cases, size in [(fields, 32), (callbacks, 9), (projections, 36)]:
        if len(cases) != size or distinct_inputs(cases) != size:
            sys.exit(f'Expected {size} distinct composition cases.')
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix='thor-compose-') as tmp:
        source = Path(tmp, 'main.thor')

        def compare(program, row, diagnostic, marker, highlight):
            check_contract(exe, source, program, row, marker, reason=(diagnostic,), highlight=highlight)
            counts[row.split()[-1]] += 1

        for row in fields:
            moved, field, alias, replace, clone, _ = row.split()
            gone, live = 'ab'[int(moved)], 'ba'[int(moved)]
            read = ('old' if alias == 'true' else 'p') + '.' + 'ab'[int(field)]
            actions = ['old:=p'] if alias == 'true' and clone == 'false' else []
            if clone == 'true':
                actions += [f'independent:=slice.clone(p.{"ab"[int(field)]})']
                read = 'independent'
            actions.append('discard_part(p)')
            if replace == 'true':
                actions.append(f'p.{gone}=make([]int,3)')
            actions += [f'_= {read}[0]', f'delete(p.{live})']
            if replace == 'true':
                actions.append(f'delete(p.{gone})')
            if clone == 'true':
                actions.append('delete(independent)')
            body = '\n    '.join(actions)
            imports = 'import "core:slice"' if clone == 'true' else ''
            compare(f"""package main
{imports}
Pair :: struct {{ a, b: []int }}
@(contract={{.consume(p.{gone}), .read(p.{live})}})
discard_part :: proc(p: Pair) {{ delete(p.{gone}) }}
main :: proc() {{
    p:=Pair{{a=make([]int,2), b=make([]int,2)}}
    {body}
}}
""", row, 'live owner', f'_= {read}[0]', read)

        permissions = ['read', 'write', 'exclusive']
        for row in callbacks:
            expected, actual, _ = row.split()
            body = '_=xs[0]' if actual == '0' else 'xs[0]=5'
            compare(f"""package main
@(contract={{.{permissions[int(expected)]}(xs)}})
Visit :: proc(xs: []int)
@(contract={{.{permissions[int(actual)]}(xs)}})
visit :: proc(xs: []int) {{ {body} }}
invoke :: proc(a: []int, f: Visit) {{ f(a) }}
main :: proc() {{
    data:=make([]int,1)
    invoke(data, visit)
    delete(data)
}}
""", row, 'Callback ownership', 'invoke(data, visit)', 'invoke(data, visit)')
        for row in projections:
            choice, released, copied, owned, _ = row.split()
            field = 'fresh' if owned == 'true' else 'view'
            sources = ['p.a','p.b','p.a,p.b'][int(choice)]
            actual = 'p.b' if choice == '1' else 'p.a'
            alias = 'alias:=result' if copied == 'true' else ''
            ref = 'alias' if copied == 'true' else 'result'
            owners = ['pair.a', 'pair.b', 'result.fresh']
            early = owners.pop(int(released))
            compare(f"""package main
Pair :: struct {{a,b:[]int}}
Result :: struct {{view,fresh:[]int}}
@(contract={{.read(p.a),.read(p.b),.return_view(r.view,{sources}),.return_owned(r.fresh)}})
Reader :: proc(p:Pair)->(r:Result)
target :: proc(p:Pair)->(r:Result) {{return Result{{view={actual}[:],fresh=make([]int,1)}}}}
via :: proc(p:Pair, read:Reader)->(r:Result) {{return read(p)}}
main :: proc(){{
    pair:=Pair{{a=make([]int,2),b=make([]int,2)}}
    result:=via(pair,target)
    {alias}
    delete({early})
    _={ref}.{field}[0]
    delete({owners[0]})
    delete({owners[1]})
}}
""", row, 'live owner', f'_={ref}.{field}[0]', f'{ref}.{field}')
    print(f'All {sum(counts.values())} composition cases agree with Lean. {dict(counts)}')


def check_cleanup(exe):
    """Compare both exits of a loop body with the modeled cleanup stack."""
    rows = lean('--cleanup', model=MODEL.with_name('VetOwnership.lean')).splitlines()
    if len(rows) != 12 or distinct_inputs(rows) != 12:
        sys.exit('Expected 12 distinct cleanup schedules.')
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix='thor-cleanup-') as tmp:
        source = Path(tmp, 'main.thor')
        for row in rows:
            before, later, manual, expected = row.split()
            for edge in ('continue', 'break', 'return'):
                program = f"""package main
@(contract={{.return_owned}})
fresh :: proc() -> []int {{ return make([]int, 1) }}
main :: proc() {{
    for i in 0..<10 {{
        a := fresh()
        alias := a
        {'defer delete(a)' if before == 'true' else ''}
        if i == 2 {{ {'delete(alias); ' * int(manual)}{edge} }}
        {'defer delete(alias)' if later == 'true' else ''}
    }}
}}
"""
                # A duplicate manual release fails before deferred actions.
                # Otherwise the first registration unwinds last. A missed
                # cleanup can point at either the loop or its allocation.
                if manual == '2':
                    marker, reason, target = 'if i ==', ('live owner',), 'alias'
                elif before == 'true':
                    marker, reason, target = 'defer delete(a)', ('deferred or scoped',), 'delete(a)'
                elif edge == 'break' and manual == '0' and later == 'true':
                    marker, reason, target = 'for i in', ('outstanding',), None
                else:
                    marker, reason, target = 'a := fresh()', ('release', 'cleanup'), 'fresh()'
                check_contract(exe, source, program, row, marker, reason=reason, highlight=target)
                counts[expected] += 1
    print(f'All {sum(counts.values())} cleanup samples agree with Lean. {dict(counts)}')


def worker_projection(args):
    """Probe facts via actual competing operations, without compiler instrumentation."""
    op, root, active_write, joined = args
    active = 'write' if active_write == 'true' else 'read'
    finishing = 'w.wait(peer)'
    submit = f'job:=w.{op}(input,inspect)'
    finish = 'w.wait(job)'
    prepare = ''
    if op == 'send':
        prepare = 'ch:=w.message(Pair); job:=w.listen(ch,inspect)'
        submit, finish = 'w.send(ch,input)', 'out:=w.join(job)'
    elif op == 'submit':
        prepare = 'q:=w.queue(Pair,1)'
        submit, finish = 'w.submit(q,input,inspect)', 'out:=w.receive(q);w.close(q)'
    elif op == 'spawn':
        finish = 'out:=w.join(job)'
    release = ('delete(a);delete(b)' if op in ('read','write')
               else 'delete(out.left.data);delete(out.right)')
    return f"""package main
import w "thor:workers"
Item :: struct($T:typeid) {{data:[]T}}
Pair :: struct {{left:Item(int),right:[]int}}
inspect :: proc(p:Pair) {{_=p.left.data[0]}}
peek :: proc(xs:[]int) {{_=xs[0]}}
main :: proc() {{
    a:=make([]int,1); b:=make([]int,1); c:=make([]int,1)
    p:=Pair{{right=b,left=Item(int){{data=a}}}}
    input:=p
    source:={'abc'[int(root)]}[:]
    peer:=w.{active}(source,peek)
    {finishing if joined == 'true' else ''}
    {prepare}
    {submit}
    {finish}
    {finishing if joined == 'false' else ''}
    {release};delete(c)
}}
""", submit


def worker_action(args):
    share, mutates, nested, right = (arg == 'true' for arg in args)
    mode = 'read' if share else 'write'
    effect = 'xs[0]+=1' if mutates else '_=xs[0]'
    field = 'right' if right else 'left'
    job = 'write' if mutates else 'read'
    body = f'j:=w.{job}(p.{field},helper);defer w.wait(j)' if nested else f'helper(p.{field})'
    return f"""package main
import w "thor:workers"
Pair :: struct {{ left,right: []int }}
helper :: proc(xs:[]int) {{{effect}}}
action :: proc(p:Pair) {{{body}}}
main :: proc() {{
    p:=Pair{{make([]int,1),make([]int,1)}}
    worker:=w.{mode}(p,action)
    w.wait(worker)
    delete(p.left);delete(p.right)
}}
""", 'worker:=w.'


def worker_parent(args):
    same, first, last, write = (arg == 'true' for arg in args)
    use = 'alias[0]+=1' if write else '_=alias[0]'
    return f"""package main
import w "thor:workers"
peek :: proc(xs:[]int) {{_=xs[0]}}
main :: proc() {{
    a:=make([]int,1);b:=make([]int,1)
    alias:=a[:]
    one:=w.read(a,peek)
    two:=w.read({'alias' if same else 'b'},peek)
    ticket:=one
    {'w.wait(ticket)' if first else ''}
    {'w.wait(two)' if last else ''}
    {use}
    {'' if last else 'w.wait(two)'}
    {'' if first else 'w.wait(ticket)'}
    delete(a);delete(b)
}}
""", use


def worker_ticket(args):
    writing, root, early, again, parent_write = args
    mode = 'write' if writing == 'true' else 'read'
    access = 'ab'[int(root)]+'[0]'
    use = f'{access}+=1' if parent_write == 'true' else f'_={access}'
    wait = 'w.wait(first)'
    return f"""package main
import w "thor:workers"
Pair :: struct {{left,right:[]int}}
inspect :: proc(p:Pair) {{_=p.left[0]}}
peek :: proc(xs:[]int) {{_=xs[0]}}
main :: proc() {{
    a:=make([]int,1);b:=make([]int,1);c:=make([]int,1)
    pair:=Pair{{a,b}}
    first:=w.{mode}(pair,inspect)
    copy:=first
    {'w.wait(copy)' if early == 'true' else '_=copy'}
    other:=w.read(c,peek)
    {wait if again == 'true' else ''}
    {use}
    {'w.wait(copy)' if early == again == 'false' else ''}
    w.wait(other)
    delete(a);delete(b);delete(c)
}}
""", wait if early == again == 'true' else use


def check_workers(exe):
    """Compare Lean's flattened payloads and intervals with full source checks."""
    rows = lean('--workers', model=MODEL.with_name('VetWorkers.lean')).splitlines()
    sizes = Counter(row.split()[0] for row in rows)
    if len(rows) != distinct_inputs(rows) or sizes != dict(read=8, write=8, spawn=8, range=16,
                                                   project=60, action=16, parent=16, ticket=32):
        sys.exit(f'Unexpected worker proof inventory: {sizes}')
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix='thor-worker-proof-') as tmp:
        source = Path(tmp, 'main.thor')
        for row in rows:
            # The aggregate model supplies a reason in addition to the
            # decision. It must be justified by the same input leaves.
            row, _, why = row.partition(':')
            operation, *args, expected = row.split()
            if operation in ('project', 'read', 'write', 'spawn'):
                if not why or (why == 'accepted') != (expected == 'true'):
                    sys.exit(f'Inconsistent worker explanation: {row} {why}')
                reason = {
                    'accepted': '',
                    'expired': 'already released or moved',
                    'view': 'whole owner',
                    'repeated': 'only once' if operation == 'spawn' else 'distinct storage',
                    'conflict': 'Wait for conflicting workers',
                }[why]
                highlight = 'input' if operation == 'project' else 'p'
            marker = 'second:=w.' if operation == 'range' else 'job:=w.'
            if operation == 'project':
                program, marker = worker_projection(args)
            elif operation == 'action':
                program, marker = worker_action(args)
                reason, highlight = 'read worker must only read', 'action'
            elif operation == 'ticket':
                program, marker = worker_ticket(args)
                writing, root, early, again, _ = args
                if early == again == 'true':
                    reason, highlight = 'Complete a job once', 'w.wait(first)'
                elif writing == 'true':
                    reason, highlight = 'exclusive access', 'ab'[int(root)]
                else:
                    reason, highlight = 'before writing', 'ab'[int(root)] + '[0]'
            elif operation == 'parent':
                program, marker = worker_parent(args)
                reason, highlight = 'before writing', 'alias[0]'
            elif operation == 'range':
                a, b = map(int, args)
                reason = 'overlap live work'
                highlight = f'w.write_range(alias,{b},{b+2},edit)'
                program = f"""package main
import w "thor:workers"
edit :: proc(xs:[]int) {{xs[0]+=1}}
main :: proc() {{
    a:=make([]int,5)
    alias:=a
    first:=w.write_range(a,{a},{a+2},edit)
    second:=w.write_range(alias,{b},{b+2},edit)
    w.wait(second)
    w.wait(first)
    delete(a)
}}
"""
            else:
                same, view, stale = (arg == 'true' for arg in args)
                cleanup = ('out:=w.join(job);delete(out.left.data);delete(out.right)'
                           if operation == 'spawn' else
                           'w.wait(job);delete(a);delete(b)')
                program = f"""package main
import w "thor:workers"
Item :: struct($T:typeid) {{data:[]T}}
Pair :: struct {{left:Item(int),right:[]int}}
inspect :: proc(p:Pair) {{_=p.right[0]}}
main :: proc() {{
    a:=make([]int,1)
    b:=make([]int,1)
    p:=Pair{{Item(int){{{'a[:]' if view else 'a'}}},{'a' if same else 'b'}}}
    {'delete(a)' if stale else ''}
    job:=w.{operation}(p,inspect)
    {cleanup}
}}
"""
            check_contract(exe, source, program, row, marker, reason=(reason,), highlight=highlight)
            counts[expected] += 1
    print(f'All {sum(counts.values())} worker cases agree with Lean. {dict(counts)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--premises', type=Path, help='save elaborated theorem and structure inputs as JSON')
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--write', action='store_true',
                        help='replace generated Rust and Odin decisions only after a successful proof check')
    action.add_argument('--compiler', type=Path, help='also compare the specified Thor build with Lean')
    action.add_argument('--write-index', action='store_true',
                        help='regenerate the index, capture and resolver modules before the full audit')
    action.add_argument('--write-parser', action='store_true',
                        help='regenerate the Odin operator and newline decisions from Lean')
    action.add_argument('--write-local', action='store_true',
                        help='regenerate the local parser decisions and Rust emission plan')
    action.add_argument('--write-render', action='store_true',
                        help='regenerate the Rust transformation dispatch from its Lean plan')
    action.add_argument('--write-print', action='store_true',
                        help='regenerate the Rust source-map edit projection from its Lean plan')
    action.add_argument('--write-delivery', action='store_true',
                        help='regenerate the Rust consumer routes from the Lean delivery plan')
    action.add_argument('--write-driver', action='store_true',
                        help='regenerate the Rust CLI routes from the Lean driver plan')
    action.add_argument('--write-handoff', action='store_true',
                        help='regenerate the independent scalar directory checker from Lean')
    args = parser.parse_args()
    if args.write_handoff:
        # The equality theorem imports the checked-in output. Generate
        # from its dependency only, so a stale or missing file is repairable.
        ordered = {}
        def include(name):
            if name in ordered:
                return
            for line in (MODEL.parent/(name+'.lean')).read_text().splitlines():
                if line.startswith('import '):
                    dep = line.split()[1]
                    if (MODEL.parent/(dep+'.lean')).is_file():
                        include(dep)
            ordered[name] = None
        include('ThorHandoffRust')
        with replay.kernel(tuple(ordered)) as (run, script):
            script.write_text('import ThorHandoffRust\n#eval IO.print ThorHandoffRust.source\n')
            body = run(str(script)).encode('utf8')
            if not body.startswith(b'// Generated from proofs/ThorHandoffRust.lean.'):
                sys.exit('Unexpected scalar directory checker')
            path = TABLE.with_name('scalar_handoff.rs')
            if not path.exists() or path.read_bytes() != body:
                path.write_bytes(body)
        return
    if args.write_render:
        with replay.kernel(('ThorRenderPlan',)) as (run, script):
            script.write_text('import ThorRenderPlan\ndef main := IO.print ThorRenderPlan.rust\n',
                              encoding='utf-8')
            body = run('--run', str(script)).encode('utf-8')
            if not body.startswith(b'// Generated by ThorRenderPlan.lean.'):
                sys.exit('Unexpected output generating render_plan.rs')
            path = ROOT/'rust/src/render_plan.rs'
            if not path.exists() or path.read_bytes() != body:
                path.write_bytes(body)
        return
    if args.write_print:
        with replay.kernel(('ThorPrintPlan',)) as (run, script):
            script.write_text('import ThorPrintPlan\ndef main := IO.print ThorPrintPlan.rust\n',
                              encoding='utf-8')
            body = run('--run', str(script)).encode('utf-8')
            if not body.startswith(b'// Generated by ThorPrintPlan.lean.'):
                sys.exit('Unexpected output generating print_plan.rs')
            path = ROOT/'rust/src/print_plan.rs'
            if not path.exists() or path.read_bytes() != body:
                path.write_bytes(body)
        return
    if args.write_delivery:
        with replay.kernel(('ThorShipPlan',)) as (run, script):
            script.write_text('import ThorShipPlan\ndef main := IO.print ThorShipPlan.rust\n',
                              encoding='utf-8')
            body = run('--run', str(script)).encode('utf-8')
            if not body.startswith(b'// Generated by ThorShipPlan.lean.'):
                sys.exit('Unexpected output generating delivery_plan.rs')
            path = ROOT/'rust/src/delivery_plan.rs'
            if not path.exists() or path.read_bytes() != body:
                path.write_bytes(body)
        return
    if args.write_driver:
        with replay.kernel(('ThorShipPlan','ThorJoinPlan')) as (run, script):
            script.write_text('import ThorJoinPlan\ndef main := IO.print ThorJoinPlan.rust\n',
                              encoding='utf-8')
            body = run('--run', str(script)).encode('utf-8')
            if not body.startswith(b'// Generated by ThorJoinPlan.lean.'):
                sys.exit('Unexpected output generating driver_plan.rs')
            path = ROOT/'rust/src/driver_plan.rs'
            if not path.exists() or path.read_bytes() != body:
                path.write_bytes(body)
        return
    if args.write_local:
        with replay.kernel(('ThorLocalPlan',)) as (run, script):
            for name, relative in [('odin', 'frontend/parser/local_plan.odin'),
                                   ('rust', 'rust/src/local_plan.rs')]:
                script.write_text(f'import ThorLocalPlan\ndef main := IO.print ThorLocalPlan.{name}\n',
                                  encoding='utf-8')
                body = run('--run', str(script)).encode('utf-8')
                if not body.startswith(b'// Generated by proofs/ThorLocalPlan.lean.'):
                    sys.exit(f'Unexpected output generating {relative}')
                path = ROOT/relative
                if not path.exists() or path.read_bytes() != body:
                    path.write_bytes(body)
        return
    if args.write_parser:
        with replay.kernel(('ThorInput', 'ThorFrontParser', 'ThorSyntaxEvents')) as (run, script):
            for model, name, relative in [('ThorFrontParser', 'precedence', 'parser/precedence.odin'),
                                          ('ThorFrontParser', 'semicolon', 'tokenizer/semicolon.odin'),
                                          ('ThorSyntaxEvents', 'events', 'parser/events.odin')]:
                script.write_text(f'import {model}\ndef main := IO.print {model}.{name}Odin\n',
                                  encoding='utf-8')
                body = run('--run', str(script))
                if not body.startswith(f'// Generated by proofs/{model}.lean.'):
                    sys.exit(f'Unexpected output generating {relative}')
                path = ROOT/'frontend'/relative
                if not path.exists() or path.read_bytes() != body.encode('utf-8'):
                    path.write_bytes(body.encode('utf-8'))
        return
    if args.write_index:
        # The independent release theorem imports the resulting Rust file.
        # Keep generation one-way, so a missing/stale file can be recovered
        # without weakening the ordinary source and kernel audits.
        generators = (('ThorIndexPlan', 'index_plan.rs', '// Generated by ThorIndexPlan.rust.'),
                      ('ThorIndexProgram', 'index_policy.rs', '// Generated by proofs/ThorIndexProgram.lean.'),
                      ('ThorExprPlan', 'capture_plan.rs', '// Generated by proofs/ThorExprPlan.lean.'),
                      ('ThorFrontMemo', 'resolver_policy.rs', '// Generated by proofs/ThorFrontMemo.lean.'),
                      ('ThorFrontPolicy', 'binding_policy.rs', '// Generated by proofs/ThorFrontPolicy.lean.'),
                      ('ThorFrontRank', 'overload_policy.rs', '// Generated by proofs/ThorFrontRank.lean.'),
                      ('ThorFrontSyntax', 'frontend_rules.rs', '// Generated by proofs/ThorFrontSyntax.lean.'),
                      ('ThorFrontScore', 'dispatch_policy.rs', '// Generated by proofs/ThorFrontScore.lean.'))
        with replay.kernel(tuple(module for module, _, _ in generators)) as (run, script):
            for module, filename, header in generators:
                script.write_text(f'import {module}\ndef main := IO.print {module}.rust\n', encoding='utf-8')
                body = run('--run', str(script))
                if not body.startswith(header):
                    sys.exit(f'Unexpected Lean output generating {filename}')
                path = TABLE.with_name(filename)
                if not path.exists() or path.read_bytes() != body.encode('utf-8'):
                    path.write_bytes(body.encode('utf-8'))
        print('Generated', ', '.join(g[1] for g in generators) + '. Review the diff and run the full kernel audit.')
        return
    tables = [(TABLE, lean()),
              (TABLE.with_name('memory_ownership_rules.rs'), lean(model=MODEL.with_name('VetOwnership.lean'))),
              (TABLE.with_name('memory_decision.rs'), lean(model=MODEL.with_name('VetVerdict.lean'))),
              (TABLE.with_name('memory_worker_rules.rs'), lean(model=MODEL.with_name('VetWorkers.lean'))),
              (ROOT/'runtime/shared/permissions.odin', lean(model=MODEL.with_name('VetTickets.lean')))]
    for path, table in tables:
        if not table.startswith(('// Generated by lean ', '// Generated by tools/check_vet_proof.py ')):
            sys.exit(table)
    check_models(args.premises)
    for path, table in tables:
        if args.write:
            path.write_bytes(table.encode('utf-8'))
        if path.read_text(encoding='utf-8') != table:
            sys.exit(f'{path.name} differs from the proof. Review the model and rerun with --write.')
    print('Lean proofs passed. All four generated Rust tables match. Generated Odin guards match.')
    if args.compiler:
        check_programs(args.compiler.resolve(strict=True))
        check_ownership(args.compiler.resolve(strict=True))
        check_cleanup(args.compiler.resolve(strict=True))
        check_composition(args.compiler.resolve(strict=True))
        check_workers(args.compiler.resolve(strict=True))
    print('Structured buffer proofs passed.')


if __name__ == '__main__':
    main()
