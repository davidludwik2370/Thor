"""Audit the conditional guarantee. Never export the production worksheet."""
import json
import re
from pathlib import Path

from verification.part_c import check as base

HERE = Path(__file__).resolve().parent
AUDIT = HERE / 'audit'
MODULES = ('UserGuarantee', 'Transport', 'Sufficiency', 'BuildExit', 'ExitCases', 'Controls')
REVIEW = AUDIT / 'review.json'
B10 = HERE / 'b10'
BINDINGS = ('HostRust', 'HostRustCases', 'InheritedOdin', 'TargetOdin', 'OdinCases',
            'ProductionBinding', 'ProofHandoff', 'HandoffCases')
RULES = ('CargoFragment', 'CargoCases', 'CargoBinding', 'CargoModel', 'CargoBoundaryCases',
         'CargoInputs', 'CargoLocked', 'CargoSelection', 'CargoInputCases',
         'CargoDirectives', 'CargoDirectiveCases', 'CargoOperations', 'CargoRevisionCases', 'CargoReview',
         'RustPrefix', 'RustPrefixCases', 'RustScriptCases', 'RustSegmentMachine', 'RustMachineCases',
         'RustPaths', 'RustPathSyntax', 'RustPathCases', 'RustBuildOps', 'RustBuildSyntax',
         'RustBuildCases', 'RustRevisionScript', 'RustBuildBoundary', 'RustBuildReview',
         'RustModuleItems', 'RustModuleGraph', 'RustCrateInputs', 'RustModuleCases',
         'RustCrateDispatch', 'RustCrateRevision',
         'RustStaticSource', 'RustStaticTypes', 'RustStaticLink', 'RustStaticCases',
         'RustStaticBoundary', 'RustStaticReview', 'RustStaticCoverage', 'RustStaticEntry',
         'RustStaticRequests', 'ArtifactScope', 'ArtifactExecution', 'ArtifactDelivery',
         'ArtifactCertificate', 'ArtifactCases',
         'RustCalls', 'RustCallCases', 'RustEffectTransport', 'RustEffectCases',
         'RustEffectBinding', 'RustCallEffects', 'RustCallReview', 'RustCallBindingCases',
         'OdinObservations', 'OdinProduct', 'OdinDelivery', 'OdinMode', 'OdinInstallation',
         'OdinModeCases')


def single(output, label):
    found = [line.removeprefix(label) for line in output.splitlines() if line.startswith(label)]
    base.need(len(found) == 1, f'Missing or ambiguous {label}inventory')
    return json.loads(found[0])


def check_inputs(production, evidence, inputs):
    rows = evidence['rows']
    slots = [production['open_witness'], *production['open_proofs']]
    base.need(production['proof_only'] is False and production['proved'] is False
              and production['external_input']['binding'] is None,
              'Review the new production status before changing the audit')
    base.need(evidence['schema'] == 1 and evidence['trusted_boundary']
              and list(evidence['external_definition']) ==
              ['documented.' + key for key in production['external_input']['required']],
              'External definition ledger disagrees with the production statement')
    base.need(len(slots) == len(set(slots)) == 29 and [r['slot'] for r in rows] == slots,
              'Review the observer and each separate production obligation')
    base.need([[r['slot'], r['inputs']] for r in rows] == inputs,
              'Direct Lean inputs changed. Review the affected obligations.')
    for row in rows:
        expected = 'witness' if row['slot'] == 'observer' else 'proof'
        base.need(row['kind'] == expected and row['work'].strip() and row['area']
                  and row['inputs'], f"Incomplete obligation {row['slot']}")


def fingerprint(root, modules, items):
    """Pin the source of definitions reached by the two propositions.

    Generated revision source contains absolute paths. Its exact generator
    output is checked against the local root, then pinned by its portable
    source inventory. Other files are read from the actual build workspace
    or the reviewed proof library.
    """
    from verification.phase3.revision import source_module
    base.need(modules == sorted(set(modules)) and
              {'P3FinalStatement', 'P3RevisionLink', 'P3Source', 'UserGuarantee'} <= set(modules),
              'Incomplete statement module inventory')
    hashes = {}
    for name in modules:
        base.need(re.fullmatch(r'\w+', name), 'Unexpected Lean module name')
        path = root / (name + '.lean')
        if not path.is_file():
            path = base.ROOT / 'proofs' / path.name
        data = base.read(path)
        if name == 'P3Source':
            base.need(data == source_module(base.ROOT, items).encode(), 'Wrong compiler source module')
            data = base.canonical(items)
        else:
            for resource in re.findall(r'\binclude_str\s+"([^"]+)"', data.decode()):
                hashes[name + '/' + resource] = base.digest(base.read(path.parent / resource))
        hashes[name] = base.digest(data)
    reviewed = ['obligations.json', 'dependencies.lean.in', 'Controls.lean', 'BuildExit.lean',
                'ExitCases.lean']
    return {'schema': 1, 'status': 'conditional', 'modules': len(modules),
            'statements': base.digest(base.canonical(hashes)),
            'controls': {key: base.digest(base.read(AUDIT / key)) for key in reviewed}}


def binding_review():
    base.need({path.stem for path in B10.glob('*.lean')} == set(BINDINGS),
              'Unregistered production binding module')
    paths = [B10 / (name + '.lean') for name in BINDINGS]
    paths += [B10 / 'audit.lean.in', AUDIT / 'trust.md', REVIEW,
              HERE / 'production-theorem.lean.in', HERE / 'production-signature.lean.in',
              HERE / 'production-inventory.json']
    return {'schema': 1, 'status': 'conditional',
            'inputs': {str(p.relative_to(HERE)): base.digest(base.read(p)) for p in paths}}


def check_handoff(root, search, production):
    base.compare(json.loads(base.read(B10 / 'review.json')), binding_review(),
                 'Production handoff review')
    target = root / 'HandoffInventory.lean'
    target.write_bytes(base.read(B10 / 'audit.lean.in'))
    output = base.run(['lean', '-DwarningAsError=true', target.name], root, search)
    base.need(single(output, 'B10 duties ') ==
              [production['open_witness'], *production['open_proofs']],
              'Handoff and production obligations disagree')
    print('Checked both directions of the 29-slot handoff and the implication to the '
          'independent guarantee for the same external inputs.', flush=True)


def check_signature_controls(root, search, draft):
    """Check that even well-typed changes to the conditional boundary fail review."""
    # The first four change the independent expectation. The last three
    # change the proposed declaration or witness. Never import a draft.
    shape = 'Unexpected production statement'
    fixed = 'Expected the fixed external interpretation and no extra premises'
    changes = [
        ('observer per recipe', '∃ obs : Observer, ∀ mode : Deployment.Recipe,',
         '∀ mode : Deployment.Recipe, ∃ obs : Observer,', shape),
        ('empty domains', 'Live s ∧ ∀ w, Laws s w →', 'True ∧ ∀ w, Laws s w →', shape),
        ('one recipe', 'let s := expectedService r mode', 'let s := expectedService r .offline', shape),
        ('missing command domain', 'OrdinaryDomain spec actual ∧', 'True ∧', shape),
        ('different interpretation', 'Binding.documented external',
         'Binding.documented (Binding.Cases.flat external)', fixed),
        ('circular premise', 'theorem compilerCorrect : ProductionStatement (Binding.documented external) :=',
         'theorem compilerCorrect : ProductionStatement (Binding.documented external) → '
         'ProductionStatement (Binding.documented external) := fun _ =>', fixed),
        ('substituted observer', '⟨by sorry, fun _recipe', '⟨(fun _ _ => ([],false)), fun _recipe',
         'Expected exactly one open observer witness'),
    ]
    probe = root / 'ConditionalProbe.lean'

    def elaborate(code):
        probe.write_text('import HandoffCases\n' + code)
        return base.run(['lean', '-DwarningAsError=true', probe.name], root, search)

    single(elaborate(draft), 'B10 slots ')
    for label, before, after, reason in changes:
        base.need(draft.count(before) == 1, f'Review conditional control: {label}')
        try:
            elaborate(draft.replace(before, after))
        except ValueError as exc:
            if reason not in str(exc):
                raise ValueError(f'Unexpected failure for {label}: {exc}') from exc
        else:
            raise ValueError(f'Conditional audit accepted {label}')
    print(f'Rejected {len(changes)} changes to the conditional statement and draft.', flush=True)


def sources():
    """Collect the registered audit inputs for the shared Lean build graph."""
    result = {}
    for directory, names in [(AUDIT, MODULES), (B10, BINDINGS), (B10/'rules', RULES)]:
        base.need({p.stem for p in directory.glob('*.lean')} == set(names),
                  f'Unregistered audit module in {directory}')
        for name in names:
            base.need(name not in result, 'Duplicate audit module: ' + name)
            result[name] = base.read(directory / (name+'.lean')).decode()
    return result


def check_rules(root, search):
    """Review provisional external rules separately from the frozen statement."""
    directory = B10 / 'rules'
    target = root / 'IndependentRules.lean'
    target.write_bytes(base.read(directory / 'audit.lean.in'))
    base.run(['lean', '-DwarningAsError=true', target.name], root, search)
    print('Checked independent external rule controls and consistency.', flush=True)


def verify(root, search, production, items):
    for name, code in sources().items():
        base.need(base.read(root/(name+'.lean')) == code.encode() and
                  (root/(name+'.olean')).is_file(), 'Missing or changed audit module: ' + name)
    target = root / 'CompletionDependencies.lean'
    target.write_bytes(base.read(AUDIT / 'dependencies.lean.in'))
    output = base.run(['lean', '-DwarningAsError=true', target.name], root, search)
    check_inputs(production, json.loads(base.read(AUDIT / 'obligations.json')),
                 single(output, 'audit inputs '))
    actual = fingerprint(root, single(output, 'audit modules '), items)
    base.compare(json.loads(base.read(REVIEW)), actual, 'Conditional statement review')
    check_handoff(root, search, production)
    check_rules(root, search)
    print(f"Checked sufficiency, controls and {actual['modules']} statement modules. "
          "Production interpretation and proofs remain open.", flush=True)
