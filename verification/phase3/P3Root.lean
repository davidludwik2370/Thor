import P3Bridges
import P3Shipping
import P3Project
import P3Native
import P3Origins

/- Exact conditional root of the workbench. Keep every data parameter
   visible in the type. An authority to fill proofs may not instantiate
   Parts, supply an alternative interface, or decide the extent of a rule. -/
namespace Production.Scaffold
open PartC
set_option autoImplicit false

structure Parts where
  spec : Origins.Specification
  machine : Native.Processor
  driver : Load.Driver
  resolve : Machine Snapshot Typed Front
  translate : Machine Typed Lowered Rewrite
  assets : Publication.Assets
  backend : Delivery.Backend
  codec : Extraction.Codec

noncomputable def Parts.contract (p : Parts) := p.spec.contract

noncomputable def develop (p : Parts) : Development where
  contract := p.contract
  machine := p.machine
  codec := p.codec
  stages :=
    {load := Load.loader p.driver, inspect := p.resolve, lower := p.translate,
     emit := Publication.emitter p.assets, send := Delivery.sender p.backend}

noncomputable def Parts.cache (p : Parts) := (develop p).service

variable (p : Parts)
noncomputable def published := (develop p).boundary
noncomputable def implementation := (develop p).compiler
noncomputable def inductionPlan : Strategy (implementation p) := (develop p).inductionPlan
def justifiesTicket := Extent.justifies (develop p)

def OnRoute (claim : Attempt → Input → Route → Prop) :=
  ∀ a x r, (implementation p).allowed a x → p.contract.raw.valid a.platform x →
    actual (implementation p) a x r → claim a x r

-- These fields are propositions only. Overlays, activation, attempts,
-- emission and launch use the SAME records as the end-to-end proof.
structure Links : Prop where
  unique : OnRoute p fun _ _ r => ThorFrontDiscovery.valid r.selected.image = true
  declarations : OnRoute p (Extent.registeredSites p.contract)
  origins : OnRoute p (Extent.lowering p.contract)
  command : OnRoute p fun a x r =>
    (p.backend.request a.platform r.emitted).1.action = .transpile ↔ generation x
  ordinary : ∀ a x y, (implementation p).allowed a x → p.contract.raw.valid a.platform x →
    (implementation p).ordinary a x = .done y → Extent.handedOff x y

theorem internal (l : Links p) : Extent.Internal (develop p) where
  physical a x r ok valid ran := by
    have unique := l.unique a x r ok valid ran
    exact ⟨unique,Load.allFiles (d := p.driver) ran.1 unique⟩
  declarations := l.declarations
  origins := l.origins
  helpers a x r ok valid ran :=
    (Shipping.originToLaunch (assets := p.assets) (api := p.backend) (r := r)
      (a := a) (x := x) ran.2.2.2.1 ran.2.2.2.2 (l.command a x r ok valid ran)).1
  cold a x r ok valid ran :=
    (Shipping.originToLaunch (assets := p.assets) (api := p.backend) (r := r)
      (a := a) (x := x) ran.2.2.2.1 ran.2.2.2.2 (l.command a x r ok valid ran)).2.1
  ordinary := l.ordinary

-- Interpret generation under the target and flag choices fixed at input
-- decoding. The two-word header distinguishes an explicit file from its
-- enclosing package. Encode collection pairs without joining their strings.
def options (session : Load.Session) : Options :=
  ⟨session.input.cwd,session.tool,ThorShipPlan.name session.job.action,
    session.job.flags,session.job.collections⟩

def requested (session : Load.Session) : List String := (options session).encode

def Settings (p : Parts) :=
  ∀ a x y r, (published p).admitted a x → generation x →
    (published p).native a x = .done y → Native.ObservedFiles p.machine a x y r →
    ∃ session, Load.readOptions p.driver a.platform x = some session ∧
      y.settings = r.entry.prefix ++ requested session ∧
      Origins.configuration p.spec.thor a.platform x = some (options session)

-- Compare the input to *every* dependent read under the selected
-- settings. An evaluation that merely stops before resolving a dependency
-- cannot count as evidence of native rejection on an invalid source.
def Dependencies (p : Parts) :=
  ∀ a x y r, (published p).admitted a x → generation x →
    (published p).native a x = .done y → Native.ObservedFiles p.machine a x y r →
    Surface.Covered (p.contract.reader a.platform y.settings) y.files r.visible

structure Proofs : Prop where
  dependencies : Dependencies p
  settings : Settings p
  steps : (develop p).Correspondence
  extent : Coherent p.contract
  links : Links p
  deferred : Deferred p.contract.raw (published p)

theorem conditions (s : Proofs p) : Extent.Conditions (develop p) :=
  ⟨s.steps,s.extent,internal p s.links,s.deferred⟩

theorem root (s : Proofs p) :
    CheckedDelivery p.contract.raw (published p) ∧
    ∀ t ∈ Register.registered, justifiesTicket p t :=
  Conditional.commandRoot (develop p) (conditions p s)

-- No conclusion about emitted bytes is possible without the exact
-- invocation. Neither a different executable nor an example is enough.
theorem deliveredSource (s : Proofs p) {a x}
    (ok : (published p).admitted a x) (valid : p.contract.raw.valid a.platform x) :
    ∃ binary y, p.machine.build a.platform Revision.sources Native.buildArgs = some binary ∧
      Runs (Native.executable p.machine Revision.sources) a
        (some (p.machine.start (Native.initial Revision.sources a x binary),Native.empty x)) (.done y) ∧
      Preserves p.contract.raw p.contract.odin a.platform x y := by
  obtain ⟨_,_,y,_,_,_,_,yes,_,preserved⟩ := Extent.completeRoute s.steps a x ok valid
  obtain ⟨binary,built,invoked⟩ := Native.executionRequired
    (cpu := p.machine) (a := a) (x := x) (t := y) yes
  exact ⟨binary,y,built,invoked,preserved⟩

def ReportsOriginal (p : Parts) :=
  ∀ a x, (published p).admitted a x → p.contract.raw.rejects a.platform x →
    ∃ checked ds, (if x.argv.head? = some "transpile" then paired x else x) = checked ∧
      (published p).native a checked = .refused ds ∧ ds ≠ [] ∧
      (∃ n ∈ ds, (published p).appropriate a.platform x n) ∧
      ∀ n ∈ ds, Origins.Original x n.primary ∧ ∀ k ∈ n.related, Origins.Original x k

theorem diagnostics (h : Proofs p) : ReportsOriginal p := by
  have delivered := (root p h).1
  intro a x allowed bad
  split
  · rename_i gen
    obtain ⟨⟨ds,refused,⟨ne,_,locations,_⟩,reason⟩,_⟩ := delivered.2 a x allowed gen bad
    exact ⟨_,ds,rfl,refused,ne,reason,Origins.explained (s := p.spec.thor)
      (p := a.platform) (x := paired x) locations⟩
  · rename_i normal
    obtain ⟨ds,refused,ne,_,locations,reason⟩ :=
      delivered.1.2.2.2 a x allowed ⟨normal,bad⟩
    exact ⟨_,ds,rfl,refused,ne,reason,Origins.explained (s := p.spec.thor)
      (p := a.platform) (x := x) locations⟩

end Production.Scaffold
