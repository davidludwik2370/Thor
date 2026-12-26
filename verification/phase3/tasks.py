"""Expose the proof-only part of the conditional handoff at checked Lean types."""
import re
from verification.part_c import check as base
from verification.phase3 import bridges

PASSES = {'load':4, 'inspect':10, 'lower':8, 'emit':6, 'send':3}
OTHER = {
    'assemblyFiles': ('groundEmitLibrary',
        'Publication.Files p.assets (implementation p).planned (implementation p).lowered'),
    'assemblyMeaning': ('groundEmitFinish',
        'Publication.Compatible p.assets (implementation p).planned (implementation p).lowered'),
    'writerOrigins': ('groundCacheOrdinary',
        '∀ a x, demanded (implementation p).allowed (implementation p).source a x → p.cache.provenance a x'),
    'coldAgreement': ('groundCacheIsolated','Isolated (implementation p) p.cache.plan'),
    'actualExecution': ('groundImplementationRun','∀ a x, demanded (implementation p).allowed (implementation p).source a x → Extraction.Accounted p.machine p.codec a x'),
    'acceptedExample': ('groundScopeInhabited','Witness.RequiredInputs p'),
    'rejectedExample': ('groundScopeRejection','Witness.InvalidInput p'),
    'reading': ('nativeRegister','Coherent p.contract'),
    'imageUnique': ('nativeRegister',
        'OnRoute p fun _ _ r => ThorFrontDiscovery.valid r.selected.image = true'),
    'selection': ('nativeRegister','OnRoute p (Extent.registeredSites p.contract)'),
    'mapped': ('nativeRegister','OnRoute p (Extent.lowering p.contract)'),
    'command': ('nativeRegister','OnRoute p fun a x r => '
        '(p.backend.request a.platform r.emitted).1.action = .transpile ↔ generation x'),
    'normalLaunch': ('nativeRegister',
        '∀ a x y, (implementation p).allowed a x → p.contract.raw.valid a.platform x → '
        '(implementation p).ordinary a x = .done y → Extent.handedOff x y'),
    'launchAgreement': ('commandRoot','Launch.Law p.spec p.machine'),
    'generationReads': ('commandRoot','Dependencies p'),
    'generationSettings': ('commandRoot','Settings p'),
    'invalidGeneration': ('commandRoot','Deferred p.contract.raw (published p)'),
}


def cases(tail, table):
    code = bridges.module(tail,table)
    pattern = (r'^theorem (ground\w+) : Local d.compiler\.(\w+) d.compiler\.(\w+) '
               r'd.compiler\.(\w+) d.compiler\.(\w+) d.inductionPlan\.(\w+) \.(\w+) := by$')
    seen = {p: set() for p in PASSES}
    for match in re.finditer(pattern,code,re.M):
        claim, stage, domain, src, dst, rank, label = match.groups()
        base.need(stage in PASSES and stage == rank and label not in seen[stage] and
                  claim == 'ground'+stage.capitalize()+label.capitalize(), 'unexpected split '+claim)
        seen[stage].add(label)
        c = '(implementation p).'
        scope = f'{c}{stage} {c}{domain} {c}{src}'
        yield stage, label, claim, 'AdvancesFinish '+scope+' .'+label, (
            'TerminalSound '+scope+' '+c+dst+' .'+label)
    base.need({s:len(labels) for s,labels in seen.items()} == PASSES,'missing transition')


def statements(tail, table):
    for stage, label, claim, progress, terminal in cases(tail,table):
        if stage == 'emit':
            continue  # All six constructor cases follow from Publication.branches.
        name = stage + label.capitalize()
        yield name+'Progress', claim, progress
        yield name+'Exit', claim, terminal
    for name, (claim, statement) in OTHER.items():
        yield name, claim, statement


def module(tail, table):
    chunks = ['''import P3Consequence
import P3Emission
namespace Production.Work
open PartC Scaffold
set_option autoImplicit false

-- Every field is a proposition. The still open definitions in Parts
-- precede this record and cannot be selected by its proof bodies.
structure Goals (p : Parts) : Prop where''']
    for name, claim, statement in statements(tail,table):
        chunks.extend(['  -- '+claim, '  '+name+' : '+statement])
    chunks += ['', 'theorem assemble (p : Parts) (h : Goals p) : Proofs p where', '  steps := {']
    groups = list(cases(tail,table))
    for stage in PASSES:
        if stage == 'emit':
            chunks.append('    emit := Publication.branches h.assemblyFiles h.assemblyMeaning')
            continue
        chunks += ['    '+stage+' := by', '      intro k', '      cases k with']
        for group, label, *_ in groups:
            if group != stage:
                continue
            n = stage+label.capitalize()
            chunks.append('      | '+label+' => exact ⟨h.'+n+'Progress,h.'+n+'Exit⟩')
    chunks.append('''    provenance := h.writerOrigins
    isolated := h.coldAgreement
    observed := h.actualExecution
    positive := Witness.accepts h.acceptedExample
    negative := Witness.refuses h.rejectedExample
  }
  extent := h.reading
  links := ⟨h.imageUnique,h.selection,h.mapped,h.command,h.normalLaunch⟩
  settings := h.generationSettings
  dependencies := h.generationReads
  deferred := h.invalidGeneration

theorem result (p : Parts) (h : Goals p) :
    Standalone p ∧ CheckedDelivery p.contract.raw (published p) ∧
    ∀ t ∈ Register.registered, justifiesTicket p t :=
  completeStatement p (assemble p h)

theorem full (p : Parts) (h : Goals p) : Statement.Full p.spec p.machine :=
  Statement.derive p (assemble p h) h.acceptedExample h.rejectedExample h.launchAgreement

-- Freeze the external meanings and processor first. Six independently
-- chosen simulation components are admissible as proof witnesses only.
-- In particular there is no existential choice of specification or CPU.
def Realizes (spec : Origins.Specification) (cpu : Native.Processor) :=
  ∃ driver resolver translator assets backend codec,
    Goals ⟨spec,cpu,driver,resolver,translator,assets,backend,codec⟩

theorem discharge {spec cpu} (h : Realizes spec cpu) : Statement.Full spec cpu := by
  obtain ⟨_,_,_,_,_,_,g⟩ := h
  exact full _ g

theorem impossible {spec cpu} (witness : ¬Statement.Full spec cpu) :
    ¬Realizes spec cpu := fun proof => witness (discharge proof)

theorem warning (p : Parts) (h : Goals p) :
    Witness.Generated p "unused_block.thor" Witness.unused :=
  Witness.applies h.acceptedExample.2 (result p h).1

end Production.Work
''')
    return '\n'.join(chunks)
