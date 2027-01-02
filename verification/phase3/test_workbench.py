"""Negative checks of the development register and the source binding."""
from copy import deepcopy
import json
import re
from pathlib import Path
import tempfile
import unittest

from . import bridges, check, completion_audit, handoff, library, tasks, standalone, worksheet, definition_map
from .revision import revision, source_module

class Register(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.tail, cls.review, cls.tasks, cls.work = check.foundation()
        cls.report = check.base.coverage()

    def test_release_rejects_stale_foundation_before_build(self):
        from unittest.mock import patch
        from tools import test_tiers
        from verification.practical import selected

        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            stale = selected.load(selected.RECORD)
            stale['foundation']['sources'] = '0' * 64
            record = out / 'selected.json'
            selected.save(record, stale)
            runner = test_tiers.Run(test_tiers.arguments(['release']), out)
            with patch.object(selected, 'RECORD', record), patch.object(runner, 'prepare') as build, \
                    patch.object(test_tiers.storage, 'prune'), patch.object(runner, 'log'):
                with self.assertRaisesRegex(ValueError, 'Selected proof inputs changed'):
                    runner.run(out)
                build.assert_not_called()
            self.assertEqual(runner.summary['status'], 'failed')

    def test_definitions_first_review(self):
        evidence = check.definition_audit.audit(self.report)
        self.assertEqual(set(evidence['rules']), set(self.report['rules']))
        self.assertEqual(set(evidence['open']), set(self.report['post_composition']['obligations']))
        self.assertFalse(evidence['production_credit'])

    def test_routes(self):
        actual = check.base.routes(self.work, self.report)
        self.assertEqual(self.review['routing'],actual)
        records = list(library.rows(self.review, self.report))
        self.assertEqual([list(k) for k,_,_ in records],actual['tickets'])
        keys = {key for key,_,_ in records}
        self.assertEqual(len(keys),1190)
        self.assertEqual(len({k[1] for k in keys if k[0]=='composition'}),7)
        self.assertEqual(len({k[1] for k in keys if k[0]=='production'}),54)
        for k,terms,deps in records:
            if k[0] == 'production':
                self.assertTrue(terms)
                self.assertFalse(deps)
                for claim in terms:
                    self.assertEqual(self.tasks[claim.removeprefix('PartC.')]['step'],k[2])
            elif k[0] in ('companion','composition'):
                self.assertFalse(terms)
                self.assertEqual(deps,[('production',k[2],step) for step in actual['stepsByFact'][k[2]]])
            elif k[2] == 'open':
                self.assertFalse(terms)
                self.assertTrue(deps)
                self.assertTrue(all(q[:2]==('companion','/'.join(k[:2])) for q in deps))
            else:
                self.assertTrue(terms)
                self.assertFalse(deps)
            self.assertTrue(set(deps) <= keys)

    def test_omission_or_duplicate(self):
        for remove in (True,False):
            altered = deepcopy(self.review)
            tickets = altered['routing']['tickets']
            if remove:
                tickets.pop()
            else:
                tickets[-1] = tickets[0]
            with self.assertRaisesRegex(ValueError, 'ticket set'):
                list(library.rows(altered,self.report))

    def test_unrelated_model_or_companion(self):
        modified = deepcopy(self.review)
        k = next(k for k in modified['routing']['tickets'] if k[2]=='open')
        k[2] = 'ThorLink.Linked'
        with self.assertRaisesRegex(ValueError, 'wrong model'):
            list(library.rows(modified,self.report))
        modified = deepcopy(self.review)
        specific = next(k for k in modified['routing']['tickets'] if k[0]=='companion')
        specific[1] = 'nonexistent'
        with self.assertRaisesRegex(ValueError, 'missing evidence'):
            list(library.rows(modified,self.report))

    def test_changed_theorem_under_unchanged_key(self):
        changed = deepcopy(self.report)
        rule = next(v for rule in changed['rules'].values()
                    for v in rule['obligations'].values() if v['claims'])
        rule['claims'][0] = 'ThorLink.project' if rule['claims'][0]!='ThorLink.project' else 'ThorLink.entry'
        other = check.base.routes(self.work,changed)
        self.assertEqual(self.review['routing']['tickets'],other['tickets'])
        with self.assertRaises(ValueError):
            check.base.compare(self.review['routing'],other,'production routes')

    def test_original_bridges_and_joins(self):
        code = bridges.module(self.tail, self.tasks)
        bridges_only = bridges.projections()
        self.assertEqual(len(bridges_only), 47)
        for name, proof in bridges_only.items():
            self.assertEqual(code.count('theorem ' + name + ' :'), 1)
            self.assertIn('exact ' + proof, code)
        for name in ['nativeCases', 'nativeGround', 'production', 'releaseRoot', 'commandRoot']:
            self.assertEqual(code.count('theorem ' + name + ' :'), 1)
        self.assertIn('variable (d : Development) (h : Extent.Conditions d)', code)
        self.assertIn('includeDeferred rfl whole h.refusal', code)
        self.assertNotIn('sorry', code)

    def test_changed_dependency_or_body(self):
        altered = deepcopy(self.tasks)
        altered['nativeCases']['needs'] = []
        with self.assertRaisesRegex(ValueError, 'changed case assignment'):
            bridges.module(self.tail, altered)
        for corrupted in [
            self.tail.replace('sorry -- bridge', 'trivial', 1),
            self.tail.replace('sorry -- binding', 'True', 1),
            self.tail.replace('theorem groundLoadFiles ', 'theorem groundLoadStart '),
            self.tail.replace('theorem releaseRoot ', 'theorem replaceRoot '),
        ]:
            with self.assertRaises(ValueError):
                bridges.module(corrupted, self.tasks)

    def test_all_statement_bodies_are_used(self):
        actual = list(tasks.statements(self.tail, self.tasks))
        code = tasks.module(self.tail,self.tasks)
        self.assertEqual(len(actual),67)
        self.assertEqual(len({n for n,_,_ in actual}),67)
        self.assertEqual(sum(k.endswith('Progress') for k,_,_ in actual),25)
        self.assertEqual(sum(k.endswith('Exit') for k,_,_ in actual),25)
        self.assertNotIn("sorry",code)
        for name,claim,statement in actual:
            self.assertIn(claim, {*bridges.projections(),'commandRoot'})
            self.assertIn('  '+name+' : '+statement,code)
            self.assertIn('h.'+name,code)
        self.assertIn('Standalone p ∧ CheckedDelivery',code)

    def test_no_free_replay_or_fictitious_printer_states(self):
        goals = {name:statement for name,_,statement in tasks.statements(self.tail, self.tasks)}
        self.assertTrue(goals['actualExecution'].endswith('Extraction.Accounted p.machine p.codec a x'))
        self.assertFalse(any(k.startswith('emit') for k in goals))
        self.assertIn('Publication.Files p.assets',goals['assemblyFiles'])
        self.assertIn('Publication.Compatible p.assets',goals['assemblyMeaning'])
        labels = {label for stage,label,*_ in tasks.cases(self.tail,self.tasks) if stage=='emit'}
        self.assertEqual(labels, {'print','helper','library','storage','worker','finish'})
        self.assertIn('emit := Publication.branches h.assemblyFiles h.assemblyMeaning',
                      tasks.module(self.tail,self.tasks))

    def test_public_statement_uses_fixed_inputs(self):
        code = tasks.module(self.tail,self.tasks)
        self.assertIn('Statement.Full p.spec p.machine', code)
        self.assertIn('Goals ⟨spec,cpu,driver,resolver,translator,assets,backend,codec⟩', code)
        self.assertIn('(h : Realizes spec cpu) : Statement.Full spec cpu', code)
        self.assertIn('(witness : ¬Statement.Full spec cpu)', code)
        # The independent source policy and the exit-time interpretation
        # must remain available without seeing any auxiliary pass.
        source = (check.HERE / 'P3Statement.lean').read_text()
        law = source[:source.index('open Scaffold')]
        for term in ['Native.evaluate cpu Revision.sources',
                     'Origins.configuration s.thor', 'Surface.contents r.visible',
                     'Native.ObservedFiles cpu', 'Execution.Same src dst y',
                     'ReadsAtExit s cpu a x y none', 'Witness.unused']:
            self.assertIn(term,law)
        for auxiliary in ['Parts', 'Load.Driver', 'Proofs', 'Register.', 'Scaffold.',
                          'codec', 'Publication.Assets', 'Delivery.Backend']:
            self.assertNotIn(auxiliary,law)

    def test_domain_is_not_just_an_arbitrary_success(self):
        goals = {name:statement for name,_,statement in tasks.statements(self.tail, self.tasks)}
        self.assertEqual(goals['acceptedExample'],'Witness.RequiredInputs p')
        self.assertEqual(goals['rejectedExample'],'Witness.InvalidInput p')
        self.assertEqual(goals['launchAgreement'],'Launch.Law p.spec p.machine')
        self.assertEqual(goals['generationReads'],'Dependencies p')
        self.assertEqual(goals['generationSettings'],'Settings p')
        self.assertIn('Witness.applies h.acceptedExample.2 (result p h).1',
                      tasks.module(self.tail,self.tasks))
        raw = (check.HERE / 'fixtures/unused_block.thor').read_bytes()
        self.assertEqual(raw, b'package main\nmain :: proc() { if true { value := 1 } }\n')

    def test_proof_handoff_preserves_the_reviewed_scope(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        self.assertFalse(plan['production_proved'])
        self.assertEqual(len(plan['rules']), 94)
        self.assertEqual(len(plan['facts']), 54)
        self.assertEqual(len(plan['combinations']), 7)
        self.assertEqual(len(plan['fields']), 67)
        self.assertEqual({k for k, step in plan['steps'].items() if not step['fields']},
                         {'D3','D4','D5'})
        self.assertEqual({field for step in plan['steps'].values() for field in step['fields']},
                         set(plan['fields']))
        self.assertEqual({k for step in plan['steps'].values() for k in step['bridges']},
                         set(bridges.projections()))
        missing = {rid+'/'+name: item['outstanding']['steps']
                   for rid, rule in plan['rules'].items()
                   for name, item in rule['obligations'].items() if item['outstanding']}
        self.assertEqual(missing, self.review['routing']['open'])
        self.assertEqual(len(missing), 189)
        self.assertNotIn('D3', missing['program-odin/extent'])
        self.assertIn('D3', plan['facts']['native.operations']['steps'])
        self.assertIn('inspectMandatoryExit', plan['steps']['C1.5j']['fields'])
        self.assertIn('launchAgreement', plan['steps']['C7.4']['fields'])

    def test_handoff_status_separates_rule_gaps_from_proofs(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        display = handoff.status(plan)
        self.assertIn('77 worksheet fields, 6 supplied terms, 71 draft proof holes', display)
        self.assertIn('Assembly inputs still needed — binder, planner, front, codec', display)
        self.assertIn('Flow.Source', display)
        self.assertIn('proof-only handoff', display)
        self.assertIn('P3ActiveSource.classified', display)
        self.assertIn('P3ActiveSource', display)
        self.assertIn('Standard.Provision.Process.Station', display)
        groups = [line.strip().split(', ') for line in display.splitlines() if line.startswith('  ')]
        self.assertIn('0 rules with no source reading yet', display)
        self.assertIn('83 rules with a restricted source definition', display)
        self.assertEqual(len(groups), 3)
        self.assertCountEqual([k for group in groups for k in group], plan['rules'])
        self.assertIn('call-query', groups[0])
        self.assertIn('call-type', groups[0])
        self.assertIn('call-site', groups[0])
        self.assertNotIn('%', display)
        for change in ('claim', 'missing', 'reclassify'):
            edited = deepcopy(plan)
            if change == 'claim':
                edited['production_proved'] = True
            elif change == 'missing':
                del edited['rules']['call-query']
            else:
                edited['rules']['call-type']['definition_review']['area'] = 'source'
            with self.subTest(change=change), self.assertRaises(ValueError):
                handoff.status(edited)

    def test_definition_inventory_is_exhaustive_and_cannot_award_credit(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        rows = {k: v['definition_review'] for k, v in plan['rules'].items()}
        self.assertEqual(definition_map.assign(self.report['rules']), rows)
        self.assertEqual(rows['names-import']['area'], 'partial')
        for module in ('P3Inspection', 'P3InspectionRoute', 'P3InspectionCases'):
            self.assertIn(module, rows['names-scope']['references'])
        for module in ('P3Driver', 'P3DriverProofs', 'P3DriverRoute'):
            self.assertIn(module, rows['program-selection']['references'])
        for module in ('P3Missing', 'P3DriverImports', 'P3DriverFailure', 'P3MissingProofs'):
            self.assertIn(module, rows['names-import']['references'])
        self.assertEqual(rows['program-migration']['area'], 'partial')
        self.assertIn('P3Migration', rows['program-migration']['references'])
        self.assertEqual(rows['program-odin']['area'], 'partial')
        for module in ('P3Companion', 'P3ProjectReplay', 'P3CompanionProofs',
                       'P3CompanionCases', 'P3CompanionDelivery'):
            self.assertIn(module, rows['program-odin']['references'])
        self.assertEqual(rows['fn-specialize']['area'], 'partial')
        self.assertIn('P3Instances', rows['fn-specialize']['references'])
        self.assertEqual(rows['phase-run']['area'], 'partial')
        self.assertIn('P3Schedule', rows['phase-policy']['references'])
        for module in ('P3ProcessJob', 'P3ChoiceCode', 'P3RuntimeCode', 'P3RuntimeSteps',
                       'P3RealizePlan', 'P3RealizeCases'):
            self.assertIn(module, rows['phase-run']['references'])
        for module in ('P3PlanGraph', 'P3PlanVolume', 'P3RealizePlan', 'P3RealizeScalar', 'P3RealizeCases'):
            self.assertIn(module, rows['program-selection']['references'])
        for module in ('P3HostAlignment', 'P3HostBridge', 'P3SourceRoute'):
            self.assertIn(module, rows['phase-run']['references'])
        for rule in ('expr-interval', 'expr-ternary', 'switch-compare', 'switch-result', 'switch-skip'):
            self.assertEqual(rows[rule]['area'], 'partial')
            for module in ('P3Decisions', 'P3DecisionProofs', 'P3DecisionTrace', 'P3DecisionTests',
                           'P3CallBody', 'P3CallSteps', 'P3Stage', 'P3Access', 'P3Owners', 'P3ContractCheck'):
                self.assertIn(module, rows[rule]['references'])
        for module in ('P3Corrections', 'P3EditSyntax', 'P3EditProofs', 'P3EditCases', 'P3EditedCommands'):
            self.assertIn(module, rows['vet-edit']['references'])
        self.assertEqual(rows['call-default']['area'], 'partial')
        for module in ('P3Instances','P3Operands','P3CallSteps','P3DefaultCases',
                       'P3DefaultProofs','P3DefaultDelivery'):
            self.assertIn(module, rows['call-default']['references'])
        self.assertEqual(rows['call-type']['area'], 'partial')
        for module in ('P3CallSyntax', 'P3Types', 'P3Instances', 'P3Operands', 'P3CallExpr',
                       'P3Query', 'P3DependentProofs', 'P3DependentCases', 'P3DependentDelivery'):
            self.assertIn(module, rows['call-type']['references'])
        for rule in ('attr-no-alloc', 'attr-ignore', 'attr-unused'):
            self.assertEqual(rows[rule]['area'], 'partial')
            for module in ('P3Attributes', 'P3AttrUses', 'P3Allocation', 'P3PackageLink',
                           'P3AttrProofs', 'P3AttrIntegrity', 'P3AttrEdits', 'P3AttrCases', 'P3AttrDelivery'):
                self.assertIn(module, rows[rule]['references'])
        for module in ('P3EditRules', 'P3AttrEdits'):
            self.assertIn(module, rows['vet-edit']['references'])
        self.assertIn('P3CaptureEdit', rows['vet-edit']['references'])
        self.assertEqual(rows['names-using']['area'], 'partial')
        for module in ('P3Promotion', 'P3Operands', 'P3CallBody', 'P3Places', 'P3AttrUses',
                       'P3PromotionProofs', 'P3PromotionCases', 'P3PromotionDelivery'):
            self.assertIn(module, rows['names-using']['references'])
        self.assertEqual(rows['loop-typed']['area'], 'partial')
        for module in ('P3Iteration', 'P3Operands', 'P3CallExpr', 'P3CallBody', 'P3CallSteps',
                       'P3IterationProofs', 'P3IterationTrace', 'P3IterationCases', 'P3IterationBoundary',
                       'P3IterationDelivery'):
            self.assertIn(module, rows['loop-typed']['references'])
        for rule in ('optional-return', 'optional-list', 'optional-panic'):
            self.assertEqual(rows[rule]['area'], 'partial')
            for module in ('P3Types', 'P3Results', 'P3CallExpr', 'P3CallBody', 'P3Access',
                           'P3CallSteps', 'P3Stage', 'P3StageProofs', 'P3Plan', 'P3ResultProofs',
                           'P3Stops', 'P3ResultTrace', 'P3ResultCases', 'P3ResultInteractions', 'P3ResultDelivery'):
                self.assertIn(module, rows[rule]['references'])
        self.assertEqual(rows['call-site']['area'], 'partial')
        for module in ('P3CallSyntax', 'P3Types', 'P3Capture', 'P3Operands', 'P3CallExpr',
                       'P3CallSteps', 'P3Instances', 'P3CaptureProofs', 'P3CaptureCases',
                       'P3CaptureDelivery'):
            self.assertIn(module, rows['call-site']['references'])
        self.assertEqual(rows['call-query']['area'], 'partial')
        for module in ('P3PackageSyntax', 'P3Instances', 'P3Query', 'P3PackageLink',
                       'P3QueryProofs', 'P3QueryCases', 'P3QueryDelivery'):
            self.assertIn(module, rows['call-query']['references'])
        self.assertEqual(rows['fn-callback']['area'], 'partial')
        for module in ('P3CallSyntax', 'P3Types', 'P3Instances', 'P3Owners', 'P3Stage',
                       'P3CallbackCases', 'P3CallbackProofs', 'P3CallbackDelivery'):
            self.assertIn(module, rows['fn-callback']['references'])
        for name in ('array', 'constraint', 'extrema', 'membership', 'power', 'struct'):
            rule = rows['expr-' + name]
            self.assertEqual(rule['area'], 'partial')
            for module in ('P3Arithmetic', 'P3Predicates', 'P3Decisions', 'P3Instances',
                           'P3ArithmeticProofs', 'P3PredicateProofs', 'P3ArithmeticCases',
                           'P3ArithmeticBoundary', 'P3ArithmeticDelivery'):
                self.assertIn(module, rule['references'])
        for name in ('expr-concat', 'expr-repeat'):
            self.assertEqual(rows[name]['area'], 'partial')
            for module in ('P3Constants', 'P3Choice', 'P3ConstantOutput', 'P3ConstantProofs',
                           'P3ConstantShape', 'P3ConstantImports', 'P3ConstantCases', 'P3ConstantDelivery'):
                self.assertIn(module, rows[name]['references'])
        self.assertEqual(rows['number-big']['area'], 'partial')
        for module in ('P3ExactNumber', 'P3NumberSyntax', 'P3NumberPlan', 'P3NumberRuntime',
                       'P3NumberProofs', 'P3NumberLifetime', 'P3NumberCases', 'P3NumberControls',
                       'P3NumberDelivery', 'P3DefinitionCoverage'):
            self.assertIn(module, rows['number-big']['references'])
        self.assertEqual(rows['phase-switch']['area'], 'partial')
        self.assertIn('P3Choice', rows['phase-switch']['references'])
        for rule in ('fn-input', 'fn-result', 'fn-named', 'scope-owner', 'storage-clean'):
            self.assertEqual(rows[rule]['area'], 'partial')
            self.assertIn('P3Owners', rows[rule]['references'])
        for rule, module in [('index-sequence', 'P3Subscript'), ('index-view', 'P3Subscript'),
                             ('binding-slice', 'P3Owners'), ('binding-slice', 'P3Access'),
                             ('eval-trap', 'P3Stops')]:
            self.assertEqual(rows[rule]['area'], 'partial')
            self.assertIn(module, rows[rule]['references'])
        for suffix in ('check', 'consume', 'exclusive', 'guard', 'read', 'return-owned',
                       'return-view', 'take', 'write'):
            rule = rows['contract-' + suffix]
            self.assertEqual(rule['area'], 'partial')
            self.assertIn('P3ContractCheck', rule['references'])
            self.assertIn('P3RelayProofs', rule['references'])
        for suffix in ('drain', 'owns'):
            rule = rows['contract-' + suffix]
            self.assertEqual(rule['area'], 'partial')
            for name in ('P3Containers', 'P3RowPaths', 'P3RowGate', 'P3RowEffects', 'P3RowTrace',
                         'P3RowMain', 'P3RowPlan', 'P3RowMachine', 'P3RowInterface', 'P3RowRoute',
                         'P3RowSound', 'P3AllResults', 'P3RowApplications'):
                self.assertIn(name, rule['references'])
        for key in ('format-fields', 'format-life'):
            self.assertEqual(rows[key]['area'], 'partial')
            for name in ('P3RichSyntax', 'P3RichPrintable', 'P3RichLayout', 'P3RichExpr', 'P3RichProofs',
                         'P3RichChains', 'P3RichCases', 'P3RichDelivery', 'P3Owners', 'P3CallSteps'):
                self.assertIn(name, rows[key]['references'])
        for key in ('format-helpers', 'basic-import'):
            self.assertEqual(rows[key]['area'], 'partial')
            for name in ('P3Library', 'P3ServiceCalls', 'P3ServiceProofs', 'P3ServiceCases',
                         'P3ServiceDelivery'):
                self.assertIn(name, rows[key]['references'])
        for key in ('basic-map', 'basic-reduce', 'basic-sort'):
            self.assertEqual(rows[key]['area'], 'partial')
            for name in ('P3ServiceCalls', 'P3Operands', 'P3SeriesRuntime', 'P3CallSteps',
                         'P3Owners', 'P3Allocation', 'P3SeriesProofs', 'P3SeriesCases',
                         'P3SeriesDelivery'):
                self.assertIn(name, rows[key]['references'])
        for key in ('collection-build', 'collection-set'):
            self.assertEqual(rows[key]['area'], 'partial')
            for name in ('P3IterationParts', 'P3Gather', 'P3GatherRuntime', 'P3Operands',
                         'P3CallExpr', 'P3CallSteps', 'P3Owners', 'P3Access', 'P3Allocation',
                         'P3GatherProofs', 'P3GatherCases', 'P3GatherDelivery'):
                self.assertIn(name, rows[key]['references'])
        self.assertEqual(rows['basic-zip']['area'], 'partial')
        for module in ('P3Zip', 'P3Access', 'P3Places', 'P3Subscript',
                       'P3ZipProofs', 'P3ZipAccess', 'P3ZipCases', 'P3ZipDelivery'):
            self.assertIn(module, rows['basic-zip']['references'])
        self.assertEqual(rows['basic-arena']['area'], 'partial')
        for module in ('P3Arena', 'P3Blocks', 'P3BlockSteps', 'P3ArenaProofs', 'P3ArenaDrain',
                       'P3ArenaHeap', 'P3ArenaCases', 'P3ArenaDelivery'):
            self.assertIn(module, rows['basic-arena']['references'])
        self.assertEqual(rows['contract-shared']['area'], 'partial')
        for module in ('P3TicketPool', 'P3Blocks', 'P3BlockSteps', 'P3TicketProofs',
                       'P3TicketHistory', 'P3TicketCases', 'P3TicketBoundary', 'P3TicketDelivery'):
            self.assertIn(module, rows['contract-shared']['references'])
        self.assertEqual(rows['contract-worker']['area'], 'partial')
        for module in ('P3WorkerLoans', 'P3WorkerPlan', 'P3WorkerSyntax', 'P3WorkerRuntime',
                       'P3WorkerProofs', 'P3WorkerHistory', 'P3WorkerCases', 'P3WorkerDelivery'):
            self.assertIn(module, rows['contract-worker']['references'])
        self.assertEqual(rows['basic-clone']['area'], 'partial')
        for module in ('P3Graph', 'P3Blocks', 'P3BlockSteps', 'P3GraphScan', 'P3GraphWalk',
                       'P3GraphReserve', 'P3GraphTopology', 'P3GraphMemory', 'P3GraphContract',
                       'P3GraphCases', 'P3GraphDelivery'):
            self.assertIn(module, rows['basic-clone']['references'])
        self.assertEqual(rows['basic-pmap']['area'], 'partial')
        for module in ('P3ServiceCalls', 'P3Operands', 'P3SeriesRuntime', 'P3CallSteps',
                       'P3MapMachine', 'P3MapProofs', 'P3MapShapes', 'P3MapTrace',
                       'P3MapCases', 'P3MapBoundary', 'P3MapEffect', 'P3MapInterleave', 'P3MapDelivery',
                       'P3MapLocal', 'P3MapSafety'):
            self.assertIn(module, rows['basic-pmap']['references'])
        self.assertEqual(rows['basic-hash']['area'], 'partial')
        for name in ('P3ValueHash', 'P3ValueHashMachine', 'P3ValueHashCases', 'P3ValueHashDelivery',
                     'P3Extension', 'P3ExtensionFields', 'P3ExtensionDelivery', 'P3ActiveSource', 'P3ExtensionTotal'):
            self.assertIn(name, rows['basic-hash']['references'])
        self.assertEqual(rows['emit-assignment']['area'], 'partial')
        for name in ('P3Arrangement', 'P3Places', 'P3PlacePlan', 'P3PlaceProofs',
                     'P3PlaceDelivery', 'P3CallBody', 'P3CallSteps', 'P3Access',
                     'P3ContractCheck', 'P3Owners', 'P3Stage'):
            self.assertIn(name, rows['emit-assignment']['references'])
        self.assertEqual(rows['vet-verdict']['area'], 'command')
        for module in ('P3Services', 'P3Ordinary', 'P3Primary', 'P3PrimaryCases', 'P3PrimaryFields',
                       'P3Verdicts', 'P3VetConfiguration', 'P3VetConfigSource',
                       'P3VetReplay', 'P3VetDelivery', 'P3VetConfigDelivery', 'P3VetQueue',
                       'P3VetPath', 'P3VetEvidence', 'P3PathDelivery', 'P3PathCases'):
            self.assertIn(module, rows['vet-verdict']['references'])
        cache = rows['phase-cache']
        self.assertEqual(cache['area'], 'implementation')
        self.assertEqual(cache['family'], 'cache')
        for module in ('P3Native', 'P3Journal', 'P3Replay', 'P3Extraction',
                       'P3PacketReplay', 'P3CacheReplies', 'P3CacheInterface', 'P3CacheTests',
                       'P3CacheTrace', 'P3CacheErasure', 'P3CacheOrders'):
            self.assertIn(module, cache['references'])
            self.assertIn(module, check.MODULES + check.TAIL)
        families = definition_map.FAMILIES
        for changed in (families[:-1], families + (('extra', *families[0][1:]),),
                        families + (('extra','complete','new','P3Flow','claimed'),),
                        families + (('extra','source','new','Missing','todo'),)):
            with self.assertRaises(ValueError):
                definition_map.assign(rows, changed)
        with self.assertRaisesRegex(ValueError,'unassigned'):
            definition_map.assign([*rows, 'new-rule'])

    def test_basic_wildcard_surface_matches_the_library(self):
        # A new public name affects collision checks even before it gets
        # its own evaluation rule. An import alone cannot expose helpers
        # used by the implementation under a private declaration.
        source = (check.ROOT / 'runtime/basic/basic.thor').read_text()
        declarations = re.findall(r'(?m)^(?:@([^\n]+)\n)?(\w+)\s*::', source)
        public = [n for attrs, n in declarations if 'private' not in attrs]
        self.assertIn('print', public)
        self.assertNotIn('_parse_int', public)
        interface = (check.HERE / 'P3Library.lean').read_text()
        names = interface.split('| .basic => [', 1)[1].split(']', 1)[0]
        self.assertCountEqual(re.findall(r'"(\w+)"', names), public)

    def test_standard_does_not_assume_source_interpretation(self):
        source = (check.HERE/'P3Standard.lean').read_text()
        definitions = source[source.index('structure Behavior'):source.index('structure Tools')]
        target = source[source.index('structure Preserved'):]
        for private in ('Locals.Rules', 'Work.Realizes', 'Origins.Specification',
                        'Origins.classify', 'Statement.admitted', 'Host.Plan', 'Scaffold.'):
            self.assertNotIn(private, definitions + target)
        self.assertNotIn('Program', definitions)
        self.assertNotIn('Attempt', definitions)
        for required in ('book a.platform x = some (opts,.valid b)',
                         'book a.platform x = some (opts,.invalid c cs)',
                         'Direct t a x opt y (some dst)', 'Direct t a x opt y none',
                         'code.behavior i o → b.may i (backMap y o)',
                         'b.must i o →', 'Native.evaluate t.processor Revision.sources',
                         't.odin a.platform x.cwd cmd files'):
            self.assertIn(required, target)
        self.assertIn('∃ rules, Adequate book (t.spec rules) ∧ Work.Realizes (t.spec rules) t.processor',
                      (check.HERE/'P3Transfer.lean').read_text())

    def test_standard_fields_cannot_be_dropped(self):
        from unittest.mock import patch
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        self.assertEqual(plan['target'], 'Production.Standard.Correct')
        self.assertEqual(plan['fixed_inputs'], ['Production.Standard.Flow.Source','Production.Standard.Provision.Process.Station'])
        required = plan['source_fields']
        self.assertEqual(set(required), {'literals','domain','settings','valid','invalid'})
        self.assertIn('↔ (book p x).isSome', required['domain'])
        self.assertIn('describes b src', required['valid'])
        self.assertIn('= .rejects c cs', required['invalid'])
        code = (check.HERE/'P3Standard.lean').read_bytes()
        for name in required:
            with self.subTest(field=name):
                altered = code.replace(('  '+name+' : ').encode(),b'  replaced : other')
                with patch.object(check.base,'read',return_value=altered):
                    with self.assertRaisesRegex(ValueError, 'source field drift'):
                        handoff.standard_statements()

    def test_command_fields_cannot_be_dropped(self):
        from unittest.mock import patch
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        self.assertEqual(plan['schema'], 21)
        self.assertEqual(list(plan['command_fields']), ['build','run','vet','reject','rewrites'])
        code = (check.HERE/'P3Standard.lean').read_bytes()
        for name in plan['command_fields']:
            with self.subTest(field=name):
                altered = code.replace(('  '+name+' : ').encode(),b'  detached : other')
                with patch.object(check.base,'read',return_value=altered):
                    with self.assertRaisesRegex(ValueError, 'command field drift'):
                        handoff.command_statements()
                changed = deepcopy(plan)
                del changed['command_fields'][name]
                with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                    worksheet.render(changed)

    def test_final_claim_separates_inputs_from_proof_holes(self):
        check.verify_files()
        checked = worksheet.claim()
        draft = worksheet.claim(draft=True)
        self.assertNotIn('sorry', checked)
        for code in (checked, draft):
            self.assertTrue(code.startswith('import P3FinalShipped\n'))
            self.assertEqual(code.count('#check (show Shipped i from {'), 1)
            self.assertNotRegex(code, r'(?m)^(?:axiom|theorem|example|opaque|def|abbrev)\b')
        self.assertEqual([line for line in draft.splitlines() if line.startswith('variable ')],
                         ['variable (i : Installation)'])
        self.assertIn('Coverage (sourceFor i) (reviewedStation i).tools.equipment', checked)
        self.assertIn('Correct (book (sourceFor i) (reviewedStation i).tools.equipment)', checked)
        expected = {
            'coverage': 'read grounded classified faults agreement literals',
            'commands': 'valid invalid build run vet rejected edits locals ordinary warning mandatory',
        }
        self.assertEqual(draft.count('sorry'), 17)
        body = checked[checked.index('#check '):]
        for group, names in expected.items():
            for name in names.split():
                self.assertEqual(checked.count(f'    {name} := {group}.{name}\n'), 1)
                self.assertEqual(draft.count(f'    {name} := by sorry\n'), 1)
                body = body.replace(f' := {group}.{name}\n', ' := by sorry\n')
        self.assertEqual(body, draft[draft.index('#check '):])
        with self.assertRaisesRegex(ValueError, 'Incomplete production definitions'):
            check.require_complete()

    def test_contact_worksheet_requires_all_four_revision_duties(self):
        checked = worksheet.contact()
        draft = worksheet.contact(draft=True)
        self.assertNotIn('sorry', checked)
        self.assertEqual(draft.count('by sorry'), 4)
        self.assertEqual([s for s in draft.splitlines() if s.startswith('variable ')],
                         ['variable (rust : Rust) (w : World)'])
        self.assertIn('#check (show Contact rust w from {', draft)
        rehearsal = checked.replace('variable (h : Contact rust w)\n', '')
        for field in ('built', 'loaded', 'defined', 'observed'):
            self.assertIn(f'  {field} := by sorry\n', draft)
            rehearsal = rehearsal.replace(f' := h.{field}\n', ' := by sorry\n')
        self.assertEqual(rehearsal, draft)

    def test_production_declaration_matches_inventory(self):
        report = check.production_inventory()
        draft = (check.HERE / 'production-theorem.lean.in').read_text()
        self.assertTrue(draft.startswith('theorem compilerCorrect : ProductionStatement (Binding.documented external) :=\n'))
        self.assertIn('⟨by sorry, fun _recipe => ⟨{', draft)
        self.assertNotRegex(draft, r'(?m)^\s*(?:axiom|def|abbrev|variable|opaque|instance)\b')
        pattern = r'(?m)^\s*(\w+) := by sorry$'
        original = re.findall(pattern, worksheet.claim(draft=True))
        revision = re.findall(pattern, (check.HERE / 'revision-bindings.lean.in').read_text())
        self.assertEqual(re.findall(pattern, draft),
                         ['consistent', 'rust', 'odin'] + revision + original)
        self.assertEqual(draft.count('sorry'), 29)
        self.assertIn('returned', revision)
        slots = ['observer', 'live.consistent', 'live.rust', 'live.odin',
                 *('link.'+f for f in revision), 'ordinaryDomain',
                 *('coverage.'+f for f in original[:6]), *('commands.'+f for f in original[6:])]
        check.check_production_slots(report, slots)
        with self.assertRaisesRegex(ValueError, 'independent documented'):
            check.require_complete()

    def test_production_inventory_rejects_stale_evidence(self):
        report = check.production_inventory()
        slots = [report['open_witness'], *report['open_proofs']]
        for wrong in [slots[1:], slots[::-1], slots + ['extra'], slots[:-1] + [slots[1]]]:
            with self.assertRaisesRegex(ValueError, 'inventory'):
                check.check_production_slots(report, wrong)
        for key, value in [('proof_only', True), ('proved', True), ('target', 'unrelated'),
                           ('recipes', ['offline']), ('schema', 2),
                           ('external_input', {**report['external_input'], 'adapter': 'test'}),
                           ('external_input', {**report['external_input'], 'primitives': 'test'}),
                           ('external_input', {**report['external_input'], 'required': ['deployment']}),
                           ('external_input', {**report['external_input'], 'binding': 'test'}),
                           ('open_proofs', slots[2:]), ('open_witness', 'world')]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                check.check_production_slots({**report, key: value}, slots)

    def test_completion_guard_requires_each_kernel_field(self):
        audit = completion_audit
        evidence = json.loads((audit.AUDIT / 'obligations.json').read_text())
        report = check.production_inventory()
        slots = [[row['slot'], row['inputs']] for row in evidence['rows']]
        audit.check_inputs(report, evidence, slots)
        for idx, (name, _) in enumerate(slots):
            with self.subTest(slot=name):
                with self.assertRaises(ValueError):
                    audit.check_inputs(report, evidence, slots[:idx] + slots[idx+1:])
                changed = deepcopy(slots)
                changed[idx][1] = []
                with self.assertRaises(ValueError):
                    audit.check_inputs(report, evidence, changed)
        for key in ('proved', 'proof_only'):
            with self.assertRaises(ValueError):
                audit.check_inputs({**report, key: True}, evidence, slots)
        wrong = deepcopy(evidence)
        wrong['rows'][0]['kind'] = 'proof'
        with self.assertRaises(ValueError):
            audit.check_inputs(report, wrong, slots)

    def test_completion_guard_rejects_ambiguous_or_missing_output(self):
        for output in ('', 'unrelated output', 'audit inputs []\naudit inputs []'):
            with self.assertRaises(ValueError):
                completion_audit.single(output, 'audit inputs ')

    def test_production_handoff_keeps_external_selection_open(self):
        audit = completion_audit
        record = json.loads((audit.B10 / 'review.json').read_text())
        self.assertEqual(record['status'], 'conditional')
        self.assertEqual(record, audit.binding_review())
        required = {'audit/review.json', 'audit/trust.md', 'b10/audit.lean.in',
                    'production-theorem.lean.in', 'production-signature.lean.in',
                    'production-inventory.json'}
        self.assertEqual(set(record['inputs']),
                         required | {'b10/' + name + '.lean' for name in audit.BINDINGS})
        report = check.production_inventory()
        self.assertIsNone(report['external_input']['binding'])
        self.assertFalse(report['proof_only'])
        self.assertFalse(report['proved'])

    def test_conditional_inventory_matches_the_reviewed_slots(self):
        # The Lean audit checks the typed ledger. Keep its human-readable
        # work list in the same order without counting older worksheets.
        plan = (check.HERE / 'conditional-step-b.md').read_text()
        section = plan.split('## Proof inventory\n', 1)[1].split('\n## ', 1)[0]
        rows = re.findall(r'^\| `([\w.]+)` \| ([^|\n]+) \| ([^|\n]+) \|$', section, re.M)
        names = [name for name, _, _ in rows]
        report = check.production_inventory()
        check.check_production_slots(report, names)
        evidence = json.loads((completion_audit.AUDIT / 'obligations.json').read_text())
        self.assertEqual(names, [item['slot'] for item in evidence['rows']])
        for name, task, example in rows:
            with self.subTest(slot=name):
                self.assertTrue(task.strip() and example.strip())
        # A renamed or retired slot must not remain a priority target.
        priorities = plan.split('## Where to spend proof effort\n', 1)[1]
        targets = re.findall(r'`((?:live|link|coverage|commands)\.\w+)`', priorities)
        self.assertTrue(targets)
        self.assertFalse(set(targets) - set(names))

    def test_conditional_controls_require_the_intended_lean_failure(self):
        from unittest.mock import patch
        signature = (check.HERE / 'production-signature.lean.in').read_text()
        body = (check.HERE / 'production-theorem.lean.in').read_text()
        draft = signature.replace('--! production declaration', body)
        ok = 'B10 slots []'
        for replies, reason in [
                ([''], 'Missing or ambiguous'),
                ([ok, ok], 'accepted observer per recipe'),
                ([ok, ValueError('unrelated import error')], 'Unexpected failure'),
                ([ok, ValueError('Unexpected production statement'), ok], 'accepted empty domains')]:
            with self.subTest(reason=reason), tempfile.TemporaryDirectory() as tmp, \
                    patch.object(check.base, 'run', side_effect=replies):
                with self.assertRaisesRegex(ValueError, reason):
                    completion_audit.check_signature_controls(Path(tmp), '', draft)

    def test_completion_guard_tracks_definitions_and_fixture_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            modules = sorted(['P3FinalStatement','P3RevisionLink','P3Source','UserGuarantee'])
            for name in modules:
                (root / (name + '.lean')).write_text('def exampleValue := 1')
            (root / 'P3Source.lean').write_text(source_module(check.ROOT, {}))
            (root / 'UserGuarantee.lean').write_text('def sample := include_str "value.txt"')
            resource = root / 'value.txt'
            resource.write_text('before')
            stamp = completion_audit.fingerprint(root, modules, {})
            self.assertEqual(stamp['status'], 'conditional')
            resource.write_text('after')
            changed = completion_audit.fingerprint(root, modules, {})
            self.assertNotEqual(stamp['statements'], changed['statements'])
            (root / 'P3RevisionLink.lean').write_text('def returned := True')
            weakened = completion_audit.fingerprint(root, modules, {})
            self.assertNotEqual(changed['statements'], weakened['statements'])
            with self.assertRaises(ValueError):
                completion_audit.fingerprint(root, modules[:-1], {})
            (root / 'P3Source.lean').write_text('def sources := []')
            with self.assertRaises(ValueError):
                completion_audit.fingerprint(root, modules, {})

    def test_ordinary_worksheet_uses_only_settled_command_goals(self):
        checked = worksheet.ordinary()
        draft = worksheet.ordinary(draft=True)
        for name in ('build', 'run', 'vet', 'rejectBuild', 'rejectRun', 'rejectVet'):
            self.assertEqual(checked.count(f'    {name} := h.{name}\n'), 1)
            self.assertEqual(draft.count(f'    {name} := by sorry\n'), 1)
        self.assertEqual(draft.count('sorry'), 6)
        self.assertNotIn('sorry', checked)
        self.assertIn('h : Extension.Tasks Extension.active installation.tools', checked)
        for text in (checked, draft):
            self.assertIn('import P3Installation\n', text)
            self.assertIn('import P3ActiveSource\n', text)
            self.assertIn('import P3ProcessDelivery\n', text)
            self.assertIn('Extension.Settled Extension.active (installation : Provision.Process.Station).tools := by', text)
            self.assertIn('apply Extension.fromTasks', text)
            for fragment in ('remainingSource', 'construction', 'Correct ',
                             'axiom ', 'Primary.Rest', 'Primary.Remaining'):
                self.assertNotIn(fragment, text)

    def test_extensions_cannot_be_omitted_from_either_target(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        for draft in (False, True):
            main = worksheet.render(plan, draft=draft)
            self.assertIn('import P3ActiveSource', main)
            self.assertIn('equipment (Extension.finish remainingSource)', main)
            self.assertNotIn('equipment remainingSource)', main)
            self.assertNotIn('Assembly remainingSource installation', main)
            ordinary = worksheet.ordinary(draft=draft)
            self.assertIn('Extension.Settled Extension.active', ordinary)
            self.assertNotIn('Primary.Settled', ordinary)
        for part in ('source', 'classification'):
            changed = deepcopy(plan)
            binding = changed['construction']
            if part == 'source':
                binding['type'] = 'Production.Standard.Sheet.Assembly remainingSource installation'
            else:
                binding['derived']['checked'] = (
                    'Production.Load.Bound.withImports (Production.Standard.Flow.Realize.rules remainingSource)')
            with self.subTest(part=part), self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render(changed, draft=True)

    def test_worksheet_has_only_typed_proof_holes(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        checked = worksheet.render(plan)
        draft = worksheet.render(plan, draft=True)
        restored = json.loads(json.dumps(plan, sort_keys=True))
        self.assertEqual(worksheet.render(restored), checked)
        self.assertEqual(worksheet.render(restored, draft=True), draft)
        rows = list(worksheet.entries(plan))
        self.assertEqual(len(rows),77)
        self.assertEqual(draft.count('by sorry'),71)
        self.assertNotIn('sorry',checked)
        self.assertNotIn('axiom ',draft)
        self.assertEqual(checked.split('end Production.Standard.Sheet')[0],
                         draft.split('end Production.Standard.Sheet')[0])
        for name, statement, group, key, steps in rows:
            self.assertTrue(steps)
            self.assertIn(f'{name} : {statement}',checked)
            self.assertIn(f'{key} := h.{name}',checked)
            self.assertIn(f'{name} := {group}.{key}',checked)
            if group == 'model' and key in handoff.SUPPLIED:
                term = handoff.SUPPLIED[key].format(parts='(construction.parts installation.tools)')
                self.assertIn(f'{name} := {term}',checked)
                self.assertIn(f'{name} := {term}',draft)
                self.assertNotIn(f'{name} := by sorry',draft)
            elif group == 'model' and key in ('acceptedExample', 'writerOrigins', 'actualExecution', 'coldAgreement'):
                local, goal, term = {
                    'acceptedExample': ('examples', 'Witness.RequiredInputs', 'examples'),
                    'writerOrigins': ('entries', 'Extraction.Replay.Entries', 'replay.1'),
                    'actualExecution': ('queries', 'Extraction.Replay.Queries', 'replay.2.1'),
                    'coldAgreement': ('comparison', 'Extraction.Replay.Comparison', 'replay.2.2')
                }[key]
                intro = f'have {local} : Production.{goal} (construction.parts installation.tools) := '
                self.assertIn(intro+'by sorry', draft)
                self.assertIn('h.'+name, checked.split(intro)[1].splitlines()[0])
                for body in checked, draft:
                    self.assertIn('import P3CacheInterface', body)
                    self.assertIn('Replay.factor examples).mpr ⟨entries,queries,comparison⟩', body)
                    self.assertIn(f'{name} := {term}', body)
            elif group == 'model' and key == 'imageUnique':
                self.assertIn('true) := h.model_imageUnique', checked)
                for body in checked, draft:
                    self.assertIn(f'{name} := uniqueImage', body)
            elif group == 'model' and key == 'selection':
                lemma = '(Production.Inspection.selection (m := construction.binder) rfl uniqueImage)'
                self.assertIn(f'{name} := {lemma}.mpr ({lemma}.mp h.{name})', checked)
                self.assertIn(f'{name} := {lemma}.mpr (by sorry)', draft)
            elif group == 'model' and key == 'assemblyFiles':
                lemma = 'Production.Publication.Resources.requirements'
                self.assertIn(f'{name} := {lemma}.mp ({lemma}.mpr h.{name})', checked)
                self.assertIn(f'{name} := {lemma}.mp (by sorry)', draft)
            else:
                self.assertIn(f'{name} := h.{name}',checked)
                self.assertIn(f'{name} := by sorry',draft)
        self.assertIn('theorem exactSheet',checked)
        self.assertIn('Correct (Reviewed.standard installation.tools.equipment (Extension.finish remainingSource)) installation.tools',draft)
        self.assertNotIn('∀ remainingSource',draft)

    def test_worksheet_constructs_the_driver_before_proofs(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        binding = plan['construction']
        self.assertEqual(binding['remaining'],
                         ['binder', 'planner', 'front', 'codec'])
        self.assertEqual(binding['derived'], {
            'checked': 'Production.Load.Bound.withImports (Production.Standard.Flow.Realize.rules (Production.Standard.Extension.finish remainingSource))',
            'driver': 'Production.Load.Bound.driver construction.checked.failure',
            'resolve': 'Production.Inspection.resolve construction.binder',
            'translate': 'Production.Publication.Mirror.compile (Production.Publication.Mirror.Envelope.attach construction.planner)',
            'assets': 'Production.Publication.Resources.assets',
            'native': 'installation.services construction.front',
            'remap': 'Production.Delivery.Child.Remap.rebuild',
            'declarations': 'Production.Delivery.Child.Decl.index',
            'diagnostics': 'Production.Delivery.Child.Services.diagnostics',
            'decoder': 'Production.Delivery.Child.Output.decode',
            'adapter': 'Production.Delivery.Child.integration construction.native',
            'backend': 'Production.Delivery.Routing.Flags.bind construction.adapter'})
        for draft in (False, True):
            body = worksheet.render(plan, draft=draft)
            assembly = body.split('structure Assembly (source : Flow.Source) (site : Provision.Process.Station) where')[1].split('noncomputable def Assembly.checked')[0]
            self.assertEqual([line.split(' : ')[0].strip() for line in assembly.splitlines() if line.strip()],
                             binding['remaining'])
            self.assertIn('Load.Bound.withImports (Flow.Realize.rules source)', body)
            self.assertNotIn('rules : Locals.Rules', assembly)
            self.assertIn('theorem forInstallation {rest : Flow.Source} {s : Provision.Process.Station} {w : Assembly rest s}', body)
            self.assertIn('⟨w.checked,Load.Bound.driver w.checked.failure,', body)
            self.assertIn('apply forInstallation (s := installation) (w := construction)', body)
            self.assertNotIn('apply reviewed (w := construction)', body)
        for key, value in [('derived', {'driver': 'mock'}), ('remaining', ['driver'])]:
            altered = deepcopy(plan)
            altered['construction'][key] = value
            with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render(altered, draft=True)

        for variant in ('old', 'mock', 'absent', 'old-map', 'manual-map',
                        'old-index', 'manual-index', 'old-policy', 'manual-policy'):
            stale = deepcopy(plan)
            if variant == 'old':
                stale['schema'] = 17
            elif variant == 'old-map':
                stale['schema'] = 18
            elif variant == 'manual-map':
                stale['construction']['derived']['remap'] = 'construction.front.remap'
            elif variant == 'old-policy':
                stale['schema'] = 20
            elif variant == 'manual-policy':
                stale['construction']['derived']['diagnostics'] = 'construction.front.diagnostics'
            elif variant == 'old-index':
                stale['schema'] = 19
            elif variant == 'manual-index':
                stale['construction']['derived']['declarations'] = 'construction.front.declarations'
            elif variant == 'mock':
                stale['construction']['derived']['decoder'] = 'construction.front.decode'
            else:
                del stale['construction']['derived']['decoder']
            with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render(stale, draft=True)

    def test_no_separate_classifier_in_reviewed_assembly(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        self.assertEqual(plan['construction']['type'], 'Production.Standard.Sheet.Assembly (Production.Standard.Extension.finish remainingSource) installation')
        for draft in (False, True):
            body = worksheet.render(plan, draft=draft)
            expected = (plan['construction']['type'] if draft else
                        'Assembly (Extension.finish remainingSource) installation')
            self.assertIn(expected, body)
            self.assertNotIn('withImports w.rules', body)
            for mutation in ('previous', 'free', 'dropped', 'detached'):
                changed = deepcopy(plan)
                binding = changed['construction']
                if mutation == 'previous':
                    changed['schema'] = 11
                elif mutation == 'free':
                    binding['remaining'].insert(0, 'rules')
                elif mutation == 'dropped':
                    del binding['derived']['checked']
                else:
                    binding['derived']['checked'] = 'Production.Load.Bound.withImports construction.rules'
                with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                    worksheet.render(changed, draft=draft)

    def test_lowerer_cannot_replace_the_original_command(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        for draft in (False, True):
            code = worksheet.render(plan, draft=draft)
            assembly = code.split('structure Assembly (source : Flow.Source) (site : Provision.Process.Station) where')[1].split('def Assembly.parts')[0]
            self.assertIn('planner : Publication.Mirror.Envelope.Producer', assembly)
            self.assertIn('Publication.Mirror.Envelope.attach w.planner', assembly)
            self.assertNotIn('planner : Publication.Mirror.Planner', assembly)
            detached = deepcopy(plan)
            detached['construction']['derived']['translate'] = (
                'Production.Publication.Mirror.compile construction.planner')
            with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render(detached, draft=draft)
            old = deepcopy(plan)
            old['schema'] = 9
            with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render(old, draft=draft)

    def test_final_invocation_is_derived_from_the_delivered_settings(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        for draft in (False, True):
            code = worksheet.render(plan, draft=draft)
            assembly = code.split('structure Assembly (source : Flow.Source) (site : Provision.Process.Station) where')[1].split('def Assembly.parts')[0]
            self.assertNotIn('adapter : Delivery.Routing.Flags.Integration', assembly)
            self.assertIn('front : Provision.Process.Driver.Front', assembly)
            self.assertNotIn('native : Delivery.Child.Services', assembly)
            self.assertIn('s.services w.front', assembly)
            self.assertIn('Delivery.Child.integration w.native', assembly)
            self.assertIn('import P3ChildAccount', code)
            self.assertIn('Delivery.Routing.Flags.bind w.adapter', assembly)
            self.assertNotIn('backend : Delivery.Backend', assembly)
            detached = deepcopy(plan)
            del detached['construction']['derived']['backend']
            detached['construction']['remaining'][2] = 'backend'
            with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render(detached, draft=draft)

    def test_backend_evidence_has_no_reply_or_replacement_program_input(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        modules = plan['rules']['emit-policy']['definition_review']['references']
        for name in ('P3RetryPath','P3Child','P3NativePatch','P3NativeReplay','P3ChildAccount','P3ChildRoute',
                     'P3BackendNotes','P3ReportPolicy','P3ReportProofs','P3Carry','P3ReportCommand'):
            self.assertIn(name, modules)
        for name in ('P3PatchCases', 'P3RetryCases', 'P3ReportCases'):
            self.assertIn(name, check.TAIL)
        fields = (check.HERE/'P3NativeReplay.lean').read_text().split('structure Services where')[1].split('def Services.declarations')[0]
        self.assertIn('Bytes → Platform → Nat → String → Call → Tree → Option Capture', fields)
        for direct in ('diagnostics', 'Findings', 'Reply', 'Feedback', '→ Bundle\n', 'Option Bundle', '→ Tree\n'):
            self.assertNotIn(direct, fields)
        stale = deepcopy(plan)
        del stale['construction']['derived']['adapter']
        with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
            worksheet.render(stale, draft=True)

    def test_process_boundary_uses_steps_for_binaries_and_status(self):
        host = (check.HERE/'P3ProcessHost.lean').read_text()
        self.assertIn('execute := k.engine.runs', host)
        self.assertIn('resume := k.continueAt', host)
        self.assertIn('requested = child ∧ k.parent.Outcome q (notify o) status', host)
        fields = host.split('structure Kernel where')[1].split('inductive Cursor')[0]
        for result in ('Observation', 'Answer', 'Report', 'Verdict'):
            self.assertNotIn(result, fields)
        self.assertIn('P3ProcessCases', check.TAIL)

    def test_module_registration_diagnostics(self):
        from unittest.mock import patch
        with patch.object(check, 'TAIL', [*check.TAIL, 'P3GeneralPlaceCases']):
            with self.assertRaisesRegex(ValueError, 'Duplicate module registration.*P3GeneralPlaceCases'):
                check.verify_files()
        with patch.object(check, 'TAIL', [x for x in check.TAIL if x != 'P3Goals']):
            with self.assertRaisesRegex(ValueError, 'Missing generated module registration.*P3Goals'):
                check.verify_files()

    def test_clean_import_order(self):
        from unittest.mock import patch
        check.verify_files()
        wrong = list(check.TAIL)
        wrong.remove('P3InspectionCases')
        wrong.insert(wrong.index('P3DriverCases'), 'P3InspectionCases')
        with patch.object(check, 'TAIL', wrong):
            with self.assertRaisesRegex(ValueError, 'P3InspectionCases requires earlier imports.*P3DriverCases'):
                check.verify_files()

    def test_input_packets_are_fixed_before_the_binder(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        for draft in (False, True):
            text = worksheet.render(plan, draft=draft)
            body = text.split('def Assembly.bind')[1].split('def Assembly.parts')[0]
            self.assertIn('Inspection.resolve w.binder', body)
            self.assertNotIn('w.resolve', body)
            changed = deepcopy(plan)
            del changed['construction']['derived']['resolve']
            changed['construction']['remaining'][0] = 'resolve'
            with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render(changed, draft=draft)

    def test_resource_reader_is_fixed_before_proving_publication(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        for draft in (False, True):
            text = worksheet.render(plan, draft=draft)
            body = text.split('def Assembly.bind')[1].split('def Assembly.parts')[0]
            self.assertIn('Publication.Mirror.compile (Publication.Mirror.Envelope.attach w.planner),Publication.Resources.assets,Delivery.Routing.Flags.bind w.adapter', body)
            self.assertNotIn('w.assets', body)
            altered = deepcopy(plan)
            del altered['construction']['derived']['assets']
            altered['construction']['remaining'].append('assets')
            with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render(altered, draft=draft)
            altered = deepcopy(plan)
            del altered['construction']['derived']['translate']
            altered['construction']['remaining'][1] = 'translate'
            with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render(altered, draft=draft)
        plan['schema'] = 8
        with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
            worksheet.render(plan)

    def test_changing_a_review_cannot_change_the_driver_requirement(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        plan['construction']['derived']['driver'] = 'mock'
        plan['construction']['remaining'].append('driver')
        with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
            worksheet.render(plan, draft=True)
        fresh = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        self.assertNotIn('driver', fresh['construction']['remaining'])
        self.assertIn('Load.Bound.driver', fresh['construction']['derived']['driver'])

    def test_worksheet_keeps_finite_loader_proofs_distinct_from_exit_soundness(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        proofs = {k for k, row in plan['fields'].items() if 'proof' in row}
        self.assertEqual(proofs, {'loadRepliesProgress', 'loadFilesProgress',
                                  'loadToolchainProgress', 'loadAssembleProgress', 'loadToolchainExit',
                                  'command'})
        for key in proofs:
            altered = deepcopy(plan)
            other = key.replace('Progress','Exit') if key.endswith('Progress') else 'loadFilesExit'
            altered['fields'][other]['proof'] = altered['fields'][key].pop('proof')
            with self.assertRaisesRegex(ValueError, 'changed supplied proofs'):
                worksheet.render(altered)
            with self.assertRaisesRegex(ValueError, 'changed supplied proofs'):
                worksheet.render(altered, draft=True)

    def test_ordinary_and_isolated_launches_share_one_service(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        for draft in (False, True):
            body = worksheet.render(plan, draft=draft)
            self.assertIn('import P3StationProofs', body)
            self.assertIn('s.services w.front', body)
            self.assertNotIn('Provision.Process.SiteModel', body)
            for kind in ('independent', 'detached', 'stale'):
                altered = deepcopy(plan)
                binding = altered['construction']
                if kind == 'independent':
                    binding['remaining'][2] = 'native'
                    del binding['derived']['native']
                elif kind == 'detached':
                    binding['derived']['native'] = 'another.services construction.front'
                else:
                    binding['type'] = 'Production.Standard.Sheet.Assembly remainingSource'
                with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                    worksheet.render(altered, draft=draft)

    def test_worksheet_shares_an_installation_across_plain_commands(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        for old in ({'schema': 10}, {'schema': 12}, {'schema': 13}, {'schema': 14}, {'schema': 15}, {'schema': 16},
                    {'fixed_inputs': ['Production.Standard.Flow.Source','Production.Standard.Provision.Process.SiteModel']},
                    {'fixed_inputs': ['Production.Standard.Flow.Source','Production.Standard.Installation']},
                    {'fixed_inputs': ['Production.Standard.Flow.Source','Production.Standard.Provision.System']},
                    {'fixed_inputs': ['Production.Standard.Flow.Source',
                                                     'Production.Standard.Tools']}):
            with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                worksheet.render({**plan, **old}, draft=True)
        for draft in (True, False):
            source = worksheet.render(plan, draft=draft)
            self.assertIn('theorem forInstallation', source)
            self.assertIn('{s : Provision.Process.Station}', source)
            self.assertIn('import P3Invoke', source)
            self.assertIn('import P3ProcessDelivery', source)
            self.assertIn('apply forInstallation (s := installation) (w := construction)', source)
            self.assertIn('construction.parts installation.tools', source)
            self.assertNotIn('reviewedTools', source)
        self.assertIn('P3Floor', plan['rules']['program-selection']['definition_review']['references'])
        for name in ('vet-verdict', 'program-selection'):
            references = plan['rules'][name]['definition_review']['references']
            for module in ('P3Installation', 'P3Joint', 'P3Availability', 'P3Floor', 'P3FloorDelivery',
                           'P3Provision', 'P3InstallInputs', 'P3InstallDelivery', 'P3Invoke',
                           'P3HostTrace', 'P3ProvisionCases', 'P3Process', 'P3ProcessVet',
                           'P3ProcessHost', 'P3ProcessOrigin', 'P3ProcessDelivery', 'P3Station', 'P3StationProofs', 'P3StationOrigin', 'P3StationCases',
                           'P3StationHistory', 'P3StationCut', 'P3StationReplay', 'P3StationLedger',
                           'P3StationRoutes', 'P3HistoryCases'):
                self.assertIn(module, references)

    def test_worksheet_rejects_disconnected_runtime_and_verdict(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        for key, previous in [
                ('schema', 4),
                ('construction', {**plan['construction'], 'derived': {}}),
                ('construction', {**plan['construction'], 'remaining': ['driver']}),
                ('reference', 'Production.Standard.Reference.extend'),
                ('fixed_inputs', ['Production.Standard.Book', 'Production.Standard.Tools'])]:
            with self.subTest(field=key):
                changed = {**plan, key: previous}
                with self.assertRaisesRegex(ValueError, 'worksheet boundary'):
                    worksheet.render(changed, draft=True)
        draft = worksheet.render(plan, draft=True)
        self.assertIn('remainingSource : Production.Standard.Flow.Source', draft)
        self.assertNotIn('remainingBook', draft)
        self.assertNotIn('remainingSource : Production.Standard.Book', draft)

    def test_worksheet_rejects_changed_domain_or_detached_goal(self):
        plan = handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        changed = deepcopy(plan)
        changed['reference'] = 'selectable'
        with self.assertRaisesRegex(ValueError,'worksheet boundary'):
            worksheet.render(changed)
        changed = deepcopy(plan)
        changed['fixed_inputs'].pop()
        with self.assertRaisesRegex(ValueError,'worksheet boundary'):
            worksheet.render(changed)
        changed = deepcopy(plan)
        del changed['source_fields']['invalid']
        with self.assertRaisesRegex(ValueError,'worksheet boundary'):
            worksheet.render(changed)
        changed = deepcopy(plan)
        for step in changed['steps'].values():
            if 'generationSettings' in step['fields']:
                step['fields'].remove('generationSettings')
        with self.assertRaisesRegex(ValueError,'unrouted worksheet field'):
            worksheet.render(changed)

    def test_proof_handoff_rejects_detached_items(self):
        from unittest.mock import patch
        with patch.dict(handoff.SUPPORT, {'C4.1':('untrackedGoal',)}):
            with self.assertRaisesRegex(ValueError, 'unknown field'):
                handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)
        with patch.dict(handoff.SUPPORT, {'C4.1':()}):
            with self.assertRaisesRegex(ValueError, 'orphan step'):
                handoff.inventory(self.tail, self.review, self.tasks, self.work, self.report)

    def test_no_implicit_promotion(self):
        check.verify_files()
        with self.assertRaisesRegex(ValueError,'Incomplete production definitions'):
            check.require_complete()

    def test_direct_probe_rejects_backend_retry(self):
        from subprocess import CompletedProcess
        events = []

        def run(argv, cwd, **_):
            events.append(argv)
            if argv[0] == 'odin':
                self.assertEqual(Path(argv[2]).read_text(), 'intermediate')
                return CompletedProcess(argv, 1, '', 'standalone mismatch')
            if argv[1] == 'check':
                return CompletedProcess(argv, 0, '', 'native fixup')
            out = cwd/'probe.odin'
            out.write_text('intermediate')
            return CompletedProcess(argv, 0, str(out)+'\n', '')

        cases = standalone.exercise(check.HERE/'fixtures/unused_block.thor',run)
        self.assertEqual(cases,[(mode,'standalone mismatch') for mode in ('initial','isolated','warm')])
        self.assertEqual([item[1] for item in events],['transpile','check']*3 + ['check'])
        self.assertFalse(Path(events[-1][2]).exists())
        self.assertIn('--no-cache',events[2])
        self.assertNotIn('--no-cache',events[4])
        self.assertEqual(events[0],events[4])
        self.assertIn('--output-dir',events[-1])
        self.assertTrue(all(args[-1]=='-file' for args in events if args[0]=='odin'))

    def test_direct_probe_refuses_changed_output(self):
        from subprocess import CompletedProcess

        def run(argv, cwd, **_):
            out = cwd/'probe.odin'
            out.write_text('replacement' if argv[0]=='odin' else 'intermediate')
            return CompletedProcess(argv, 0, str(out)+'\n', '')

        with self.assertRaisesRegex(RuntimeError,'artifact changed'):
            standalone.exercise(check.HERE/'fixtures/quad.thor',run)

    def test_package_probe_refuses_changed_helper(self):
        from subprocess import CompletedProcess

        def run(argv, cwd, **_):
            out = cwd / 'unit'
            if argv[0] == 'odin':
                self.assertEqual(argv, ('odin','check',out))
                (out / 'helper.odin').write_text("edited")
                return CompletedProcess(argv,0,'','')
            out.mkdir()
            (out / 'main.odin').write_text("package main")
            (out / 'helper.odin').write_text("original")
            return CompletedProcess(argv,0,str(out)+'\n','')

        with self.assertRaisesRegex(RuntimeError,'artifact changed'):
            standalone.exercise(check.HERE / 'fixtures/two files',run)

    def test_collection_replay_has_no_extra_inputs(self):
        with tempfile.TemporaryDirectory() as folder:
            cwd = Path(folder).resolve()
            out = cwd / '.thor-rust-build' / 'project'
            out.mkdir(parents=True)
            manifest = out / 'thor-manifest.json'
            tool = cwd / 'tool'
            runtime = tool / 'lib' / ('runtime-rust-' + '0' * 24)
            runtime.mkdir(parents=True)
            original = [f'-collection:{name}={location}' for name,location in
                        [('__thor_project',out), ('thor',runtime), ('__thor_runtime',runtime)]]
            from unittest.mock import patch
            with patch.object(standalone,'THOR',tool/'thor'):
                for changes in [[], ['-disable-assert'], ['-ignore-warnings'], ['-file'],
                                [original[0]], ['-collection:other=' + str(runtime)]]:
                    with self.subTest(changes=changes):
                        manifest.write_text(json.dumps({'odin_environment':{},
                                                       'odin_flags':original+changes}))
                        if not changes:
                            actual = standalone.collection_args(cwd,out)
                            self.assertEqual(actual,tuple(original))
                        else:
                            with self.assertRaises(RuntimeError):
                                standalone.collection_args(cwd,out)
                for opts,env in [([f'-collection:__thor_project={cwd}', *original[1:]],{}),
                                 (original, {'EXTRA':'test'}), (original[:-1],{})]:
                    manifest.write_text(json.dumps({'odin_environment':env,'odin_flags':opts}))
                    with self.assertRaises(RuntimeError):
                        standalone.collection_args(cwd,out)

    def test_standalone_sdk_is_evidence_only(self):
        from subprocess import CompletedProcess
        from unittest.mock import patch
        from . import standalone_sdk
        with tempfile.TemporaryDirectory() as folder:
            cwd = Path(folder).resolve()
            out = cwd / '.thor-rust-build' / 'project'
            sdk = out / '.thor-sdk-linked-123456789abc' / 'odin'
            source = sdk / 'core/math/math_basic.odin'
            source.parent.mkdir(parents=True)
            runtime = cwd / 'lib' / ('runtime-rust-' + '0' * 24)
            runtime.mkdir(parents=True)
            flags = [f'-collection:{key}={value}' for key, value in
                     [('__thor_project', out), ('__thor_runtime', runtime), ('thor', runtime)]]
            manifest = out / 'thor-manifest.json'
            entry = out / 'main.odin'
            name = '__thor_123456789abc_checked_98'
            entry.write_text(f'package main\nimport selected "core:math"\nf :: selected.{name}()')
            source.write_text(f'{name} :: proc() {{}}')
            original = {'ODIN_ROOT': str(sdk)}
            manifest.write_text(json.dumps({'odin_flags': flags, 'odin_environment': original}))
            reason = f"main.odin(3:6) Error: '{name}' is not declared by 'selected'"
            launched = []

            def respond(code, out_text='', err='', mutate=False):
                def run(argv, **kwargs):
                    launched.append(argv)
                    self.assertEqual(argv, ['odin', 'run', out, *flags])
                    self.assertNotIn('env', kwargs)
                    self.assertEqual(kwargs['cwd'], cwd)
                    if mutate:
                        source.write_text('changed')
                    return CompletedProcess(argv, code, out_text, err)
                return run

            with patch.object(standalone, 'THOR', cwd / 'thor'):
                with self.assertRaisesRegex(RuntimeError, 'environment change'):
                    standalone.collection_args(cwd, out)
                reported = standalone_sdk.compare(cwd, out, '3', run=respond(1, err=reason))
                self.assertEqual(reported, name)
                self.assertEqual(len(launched), 1)
                # A match in another SDK package does not establish
                # the declaration used by this import.
                with self.assertRaises(RuntimeError):
                    standalone_sdk.compare(cwd, out, '3', run=respond(1, err=reason),
                                           module='core:time')
                caller = entry.read_text()
                entry.write_text(caller.replace('core:math', 'core:time'))
                with self.assertRaises(RuntimeError):
                    standalone_sdk.compare(cwd, out, '3', run=respond(1, err=reason),
                                           module='core:time')
                time_source = sdk / 'core/time/time.odin'
                time_source.parent.mkdir()
                time_source.write_text(source.read_text())
                found = standalone_sdk.compare(cwd, out, '3', run=respond(1, err=reason),
                                               module='core:time')
                self.assertEqual(found, name)
                with self.assertRaises(RuntimeError):
                    standalone_sdk.compare(cwd, out, '3', run=respond(1, err=reason))
                entry.write_text(caller)
                success = standalone_sdk.compare(cwd, out, '3', run=respond(0, '3'))
                self.assertIsNone(success)
                for bad in (respond(0, '4'), respond(1, err='other'), respond(2, err=reason),
                            respond(1, err=reason + '\nmain.odin(4:8) Error: different'),
                            respond(1, err=reason.replace('selected', 'unknown')),
                            respond(1, err=reason.replace('_98', '_99'))):
                    with self.assertRaises(RuntimeError):
                        standalone_sdk.compare(cwd, out, '3', run=bad)
                with self.assertRaisesRegex(RuntimeError, 'changed during'):
                    standalone_sdk.compare(cwd, out, '3', run=respond(0, '3', mutate=True))
                for env, options in (({'ODIN_ROOT': str(cwd)}, flags),
                                     ({**original, 'OTHER': '1'}, flags),
                                     (original, flags + ['-disable-assert'])):
                    manifest.write_text(json.dumps({'odin_flags': options, 'odin_environment': env}))
                    with self.assertRaises(RuntimeError):
                        standalone_sdk.snapshot(cwd, out)

    def test_observes_generated_dependencies_outside_entry(self):
        with tempfile.TemporaryDirectory() as folder:
            cwd = Path(folder).resolve()
            root = cwd / '.thor-rust-build' / 'project'
            entry = root / 'src' / 'app'
            entry.mkdir(parents=True)
            (entry / 'main.odin').write_text("package main")
            (root / 'thor-manifest.json').write_text("{}")
            sibling = root / 'src' / 'library.odin'
            sibling.write_text("original")
            before = standalone.observe_all(cwd,entry,True,True)
            sibling.write_text("edited")
            after = standalone.observe_all(cwd,entry,True,True)
            self.assertEqual(before[0],after[0])
            self.assertNotEqual(before[1],after[1])

    def test_wrong_printed_path(self):
        from subprocess import CompletedProcess
        for name in ['', 'out.odin', 'first.odin\nsecond.odin\n', 'quad.thor\n']:
            with self.subTest(entry=name):
                def run(argv, cwd, **_):
                    self.assertEqual(argv[1],'transpile')
                    return CompletedProcess(argv,0,name,'')
                with self.assertRaisesRegex(RuntimeError,'entry path|output location'):
                    standalone.exercise(check.HERE / 'fixtures/quad.thor',run)

    def test_missing_package_entry(self):
        with tempfile.TemporaryDirectory() as folder:
            base = Path(folder)
            (base / 'sub').mkdir()
            (base / 'sub' / 'main.odin').write_text('package main')
            with self.assertRaisesRegex(RuntimeError,'No Odin source'):
                standalone.observe(base,True)

    def test_source_presence_and_bytes(self):
        items = revision(check.ROOT,self.review)
        text = source_module(check.ROOT,items)
        self.assertEqual(text.count('include_str '),len(items))
        self.assertIn('rust/src/memory_product.rs', items)
        self.assertEqual(len(items),380)
        changed = deepcopy(self.review)
        changed['inputs']['rust/src/driver_plan.rs'] = '0'*64
        with self.assertRaisesRegex(ValueError,'Changed production source'):
            revision(check.ROOT,changed)
        del changed['inputs']['rust/src/driver_plan.rs']
        with self.assertRaisesRegex(ValueError,'source set change'):
            revision(check.ROOT,changed)

    def test_vet_source_positions_follow_bytes_and_require_unique_sites(self):
        name = 'rust/src/memory_verdict.rs'
        table = b'fn covered_flag(flag: &str) -> bool {'
        entry = b'    if project.frontend.test {\n'
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            f = root/name
            f.parent.mkdir(parents=True)
            for prefix in (b'', '// π\n'.encode()):
                data = prefix + table + b'\n}\n' + prefix + entry
                f.write_bytes(data)
                module = source_module(root, {name: 'fixture'})
                self.assertIn(f'def vetTableStart : Nat := {len(prefix)}\n', module)
                self.assertIn(f'def vetEntryStart : Nat := {len(data)-len(entry)}\n', module)
            for marker in (table, entry):
                for bad in (data.replace(marker, b''), data + marker):
                    f.write_bytes(bad)
                    with self.assertRaisesRegex(ValueError, 'Expected one vet'):
                        source_module(root, {name: 'fixture'})

    def test_extra_source_is_not_ignored(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)/'rust/src'
            p.mkdir(parents=True)
            (p/'unexpected.rs').write_text('fn example() {}')
            with self.assertRaisesRegex(ValueError,'source set change'):
                revision(Path(tmp),{'inputs':{}})

if __name__ == '__main__':
    unittest.main()
