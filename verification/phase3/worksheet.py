"""A typed, proof-only worksheet. The checked version contains no admissions."""
from verification.part_c.check import need
from verification.phase3.handoff import SUPPLIED, BINDING

# No production data in this file can be defined by a proof field.
HEADER = """import P3ActiveSource
import P3Invoke
import P3ProcessDelivery
import P3ChildAccount
import P3ChildRoute
import P3ReportCommand
import P3StationProofs
import P3CacheInterface
import P3Floor
import P3DriverFailure
import P3RealizeScalar
import P3Projection
import P3InspectionRoute
import P3EnvelopeRoute
namespace Production.Standard.Sheet
open PartC Scaffold
set_option autoImplicit false

structure Construction where
  rules : Locals.Rules
  driver : Load.Driver
  resolve : Machine Snapshot Typed Front
  translate : Machine Typed Lowered Rewrite
  assets : Publication.Assets
  backend : Delivery.Backend
  codec : Extraction.Codec

def Construction.parts (w : Construction) (t : Tools) : Parts :=
  ⟨t.spec w.rules,t.processor,w.driver,w.resolve,w.translate,w.assets,w.backend,w.codec⟩

-- Only the generic equivalence theorem ranges over drivers. In the
-- reviewed proof it is derived from the operational reader, with no
-- opportunity to provide a second option parser or settings table.
-- The independent language input determines both interpretations.
-- Only the general Construction can still carry a free classifier.
structure Assembly (source : Flow.Source) (site : Provision.Process.Station) where
  binder : Inspection.Binder
  planner : Publication.Mirror.Envelope.Producer
  front : Provision.Process.Driver.Front
  codec : Extraction.Codec

noncomputable def Assembly.checked {source : Flow.Source} {s : Provision.Process.Station} (_w : Assembly source s) :=
  Load.Bound.withImports (Flow.Realize.rules source)

def Assembly.native {source : Flow.Source} {s : Provision.Process.Station} (w : Assembly source s) :=
  s.services w.front

def Assembly.adapter {source : Flow.Source} {s : Provision.Process.Station} (w : Assembly source s) :=
  Delivery.Child.integration w.native

noncomputable def Assembly.bind {source : Flow.Source} {s : Provision.Process.Station} (w : Assembly source s) : Construction :=
  ⟨w.checked,Load.Bound.driver w.checked.failure,Inspection.resolve w.binder,Publication.Mirror.compile (Publication.Mirror.Envelope.attach w.planner),Publication.Resources.assets,Delivery.Routing.Flags.bind w.adapter,w.codec⟩

noncomputable def Assembly.parts {source : Flow.Source} {s : Provision.Process.Station} (w : Assembly source s) (t : Tools) : Parts := w.bind.parts t

structure Fields (book : Book) (p : Parts) : Prop where
"""


def entries(plan):
    """Single ownership of each proof even when multiple steps require it."""
    needed = plan['fields']
    reference = ['literals','domain','settings','valid','invalid']
    commands = ['build','run','vet','reject','rewrites']
    need(plan['schema'] == 21 and plan.get('construction') == BINDING and
         len(needed) == 67 and set(plan['source_fields']) == set(reference) and
         set(plan['command_fields']) == set(commands) and
         plan['target'] == 'Production.Standard.Correct' and
         plan['reference'] == 'Production.Standard.Reviewed.standard' and
         plan['fixed_inputs'] == ['Production.Standard.Flow.Source','Production.Standard.Provision.Process.Station'],
         'unexpected worksheet boundary')
    need({key: row['proof'] for key, row in needed.items() if 'proof' in row} == SUPPLIED,
         'changed supplied proofs')
    routes = {k: [] for k in needed}
    for step, row in plan['steps'].items():
        for name in row['fields']:
            need(name in routes, 'unknown worksheet field')
            routes[name].append(step)
    for name in reference:
        statement = plan['source_fields'][name]
        # Preserve the binder p inside the proposition. It denotes a
        # Platform there. The s local is bound to the postulated parts.
        yield 'reference_'+name, 'let s := p.spec; '+statement, 'source', name, ['D2']
    for name in commands:
        statement = plan['command_fields'][name]
        tools = 'let t : Tools := ⟨p.machine,p.spec.engine,p.spec.equipment⟩; '
        yield 'command_'+name, tools+statement, 'command', name, ['D2']
    for name, row in sorted(needed.items()):
        need(routes[name], 'unrouted worksheet field '+name)
        yield 'model_'+name, row['type'], 'model', name, sorted(routes[name])


def render(plan, draft=False):
    rows = list(entries(plan))
    need(len({ident for ident,*_ in rows}) == 77, 'duplicate worksheet slot')
    code = [HEADER.rstrip()]
    for ident, statement, _, _, steps in rows:
        code.extend(('  -- '+', '.join(steps), f'  {ident} : {statement}'))
    code.append("""
variable {book : Book} {t : Tools} {w : Construction}

theorem applySheet (h : Fields book (w.parts t)) : Obligations book t := by
  refine ⟨w.rules,?_,⟨w.driver,w.resolve,w.translate,w.assets,w.backend,w.codec,?_⟩,?_⟩""")
    for kind in ('source','model','command'):
        code.append('  · exact {')
        for ident, _, group, key, _ in rows:
            if group == kind:
                code.append(f'      {key} := h.{ident}')
        code.append('    }')
    code.append("""
theorem splitSheet (h : Obligations book t) : ∃ w : Construction, Fields book (w.parts t) := by
  obtain ⟨rules,source,⟨driver,resolve,translate,assets,backend,codec,model⟩,command⟩ := h
  refine ⟨⟨rules,driver,resolve,translate,assets,backend,codec⟩,?_⟩
  exact {""")
    for ident, _, group, key, _ in rows:
        code.append(f'    {ident} := {group}.{key}')
    code.append("""  }

theorem exactSheet : (∃ w : Construction, Fields book (w.parts t)) ↔ Obligations book t :=
  ⟨fun ⟨_,h⟩ => applySheet h,splitSheet⟩

theorem deliver (h : Fields book (w.parts t)) : Correct book t :=
  discharge (applySheet h)

theorem reviewed {rest : Flow.Source}
    (h : Fields (Reviewed.standard t.equipment rest) (w.parts t)) :
    Correct (Reviewed.standard t.equipment rest) t :=
  deliver h

theorem withLoader {rest : Flow.Source} {s : Provision.Process.Station} {w : Assembly rest s}
    (h : Fields (Reviewed.standard t.equipment rest) (w.parts t)) :
    Correct (Reviewed.standard t.equipment rest) t :=
  reviewed (w := w.bind) h

-- At the reviewed boundary the five plain services are inseparable.
-- Keep generic Tools in the equivalence theorem above.
theorem forInstallation {rest : Flow.Source} {s : Provision.Process.Station} {w : Assembly rest s}
    (h : Fields (Reviewed.standard s.tools.equipment rest) (w.parts s.tools)) :
    Correct (Reviewed.standard s.tools.equipment rest) s.tools :=
  withLoader (w := w) h

end Production.Standard.Sheet
""")
    # Intentionally no universal binder over the language or installation.
    # Missing constants must fail elaboration until a binding is supplied.
    if draft:
        code.append("""-- DRAFT ONLY. Supply independently reviewed constants before starting.
-- remainingSource : Production.Standard.Flow.Source
-- installation : Production.Standard.Provision.Process.Station
-- construction  : Production.Standard.Sheet.Assembly (Production.Standard.Extension.finish remainingSource) installation
open Production.Standard Production.Standard.Sheet in
theorem reviewedTranslation :
    Correct (Reviewed.standard installation.tools.equipment (Extension.finish remainingSource)) installation.tools := by
  apply forInstallation (s := installation) (w := construction)""")
    else:
        # Rehearse the exact worksheet with an explicit premise for
        # each field. This module never depends on an admitted term.
        code.append("""open Production.Standard Production.Standard.Sheet in
example (remainingSource : Flow.Source) (installation : Provision.Process.Station) (construction : Assembly (Extension.finish remainingSource) installation)
    (h : Fields (Reviewed.standard installation.tools.equipment (Extension.finish remainingSource)) (construction.parts installation.tools)) :
    Correct (Reviewed.standard installation.tools.equipment (Extension.finish remainingSource)) installation.tools := by
  apply forInstallation (s := installation) (w := construction)""")
    image = 'by sorry' if draft else 'h.model_imageUnique'
    code.append("""  have uniqueImage : Production.Scaffold.OnRoute (construction.parts installation.tools)
      (fun _ _ r => ThorFrontDiscovery.valid r.selected.image = true) := """ + image)
    # Construct all three original cache duties together. A single positive
    # demand makes the per-entry characterization necessary as well as sufficient.
    parts = '(construction.parts installation.tools)'
    replay = 'Production.Extraction.Replay'
    for local, goal, proof in (
            ('examples', 'Production.Witness.RequiredInputs', 'h.model_acceptedExample'),
            ('entries', replay+'.Entries', f'({replay}.exactOrigins examples).mp h.model_writerOrigins'),
            ('queries', replay+'.Queries', f'({replay}.exactQueries entries).mp h.model_actualExecution'),
            ('comparison', replay+'.Comparison',
             f'({replay}.exactComparison entries h.model_actualExecution).mp h.model_coldAgreement')):
        term = 'by sorry' if draft else proof
        code.append(f'  have {local} : {goal} {parts} := {term}')
    code.append(f'  have replay := ({replay}.factor examples).mpr ⟨entries,queries,comparison⟩')
    shared = {'acceptedExample': 'examples', 'writerOrigins': 'replay.1',
              'actualExecution': 'replay.2.1', 'coldAgreement': 'replay.2.2'}
    code.append('  exact {')
    for ident, _, group, key, steps in rows:
        code.append('    -- '+', '.join(steps))
        if group == 'model' and key in SUPPLIED:
            term = SUPPLIED[key].format(parts='(construction.parts installation.tools)')
        elif group == 'model' and key in shared:
            term = shared[key]
        elif group == 'model' and key == 'imageUnique':
            term = 'uniqueImage'
        elif group == 'model' and key == 'selection':
            lemma = '(Production.Inspection.selection (m := construction.binder) rfl uniqueImage)'
            inputs = 'by sorry' if draft else f'{lemma}.mp h.{ident}'
            term = f'{lemma}.mpr ({inputs})'
        elif group == 'model' and key == 'assemblyFiles':
            inputs = 'by sorry' if draft else 'Production.Publication.Resources.requirements.mpr h.'+ident
            term = f'Production.Publication.Resources.requirements.mp ({inputs})'
        else:
            term = 'by sorry' if draft else 'h.'+ident
        code.append(f'    {ident} := {term}')
    code.append('  }\n')
    return '\n'.join(code)


def ordinary(draft=False):
    """Six projections of the primary target, independent of the unfinished source."""
    code = ['import P3Installation', 'import P3PrimaryFields', 'import P3ActiveSource', 'import P3Invoke', 'import P3ProcessDelivery', 'import P3StationProofs', 'open Production.Standard in']
    if draft:
        code.insert(2, '-- DRAFT ONLY. Supply the reviewed installation before starting.')
        code.append('theorem ordinaryCommands :')
    else:
        code.append('example (installation : Provision.Process.Station) (h : Extension.Tasks Extension.active installation.tools) :')
    code.extend(['    Extension.Settled Extension.active (installation : Provision.Process.Station).tools := by', '  apply Extension.fromTasks', '  exact {'])
    for name in ('build', 'run', 'vet', 'rejectBuild', 'rejectRun', 'rejectVet'):
        proof = 'by sorry' if draft else 'h.' + name
        code.append(f'    {name} := {proof}')
    code.append('  }\n')
    return '\n'.join(code)


def claim(draft=False):
    """Print an open proof term for one independently fixed installation."""
    code = [
        'import P3FinalShipped',
        'namespace Production.Standard.Final',
        'set_option autoImplicit false',
        'variable (i : Installation)',
    ]
    if draft:
        code += [
            '-- DRAFT ONLY. Fix i to the reviewed external installation before proving.',
            '-- This checks the shape of the term and declares no theorem.',
        ]
    else:
        # Rehearse the identical term with local projections. These variables
        # exist only in the structural check and never enter the statement.
        code += [
            'variable (coverage : Coverage (sourceFor i) (reviewedStation i).tools.equipment)',
            'variable (commands : Correct (book (sourceFor i) (reviewedStation i).tools.equipment)',
            '    (reviewedStation i).tools)',
        ]
    code.append('#check (show Shipped i from {')
    for group, fields in (
        ('coverage', 'read grounded classified faults agreement literals'),
        ('commands', 'valid invalid build run vet rejected edits locals ordinary warning mandatory'),
    ):
        code.append(f'  {group} := {{')
        for field in fields.split():
            body = 'by sorry' if draft else f'{group}.{field}'
            code.append(f'    {field} := {body}')
        code.append('  }')
    code.append('})')
    code.append('end Production.Standard.Final\n')
    return '\n'.join(code)


def contact(draft=False):
    """Keep revision duties separate from external toolchain assumptions."""
    code = [
        'import P3FinalEnvironment',
        'namespace Production.Standard.Final.Boundary',
        'set_option autoImplicit false',
        'variable (rust : Rust) (w : World)',
    ]
    if not draft:
        code.append('variable (h : Contact rust w)')
    code.append('#check (show Contact rust w from {')
    for name in ('built', 'loaded', 'defined', 'observed'):
        proof = 'by sorry' if draft else 'h.' + name
        code.append(f'  {name} := {proof}')
    code.extend(['})', 'end Production.Standard.Final.Boundary\n'])
    return '\n'.join(code)
