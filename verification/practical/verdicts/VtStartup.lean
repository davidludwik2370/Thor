import VtSelection

namespace Practical.Verdicts.Startup
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open General General.Source General.Source.Sequence.Fold
open Native

-- Required standard-library inputs belong to the interpreted project.
-- Only the observed review can be missing. Compare contents as well as
-- filenames, and exclude custom configurations from the ordinary profile.
abbrev Runtime := List (String × ThorInput.Bytes)
structure Project where
  input : Selection.Input
  runtime : Runtime := []
  customTarget : Bool := false

structure Audit where
  inspected : Option Selection.Key
  reviewed : Option Runtime := none

def cmd (p : Project) := p.input.request.command
def selected (p : Project) := Selection.select p.input
def mains (p : Project) := if (selected p).isSome then 1 else 0

def early (p : Project) (a : Audit) :=
  (cmd p).action == .vet && Configuration.eligible (cmd p) &&
  (selected p).isSome && decide (a.inspected = selected p)

def supported (p : Project) :=
  ["macos","linux"].contains p.input.host.1 &&
  ["aarch64","amd64","x86_64"].contains p.input.host.2 &&
  !p.customTarget && !(cmd p).flags.any (fun f => f.startsWith "-define:" || f == "-disable-assert")

def late (p : Project) (a : Audit) :=
  p.runtime.isEmpty || (supported p && decide ((p.runtime.map Prod.fst).Nodup) &&
    decide (a.reviewed = some p.runtime))

def ready (p : Project) (a : Audit) := early p a && late p a

variable {p : Project} {a : Audit}

theorem selectedEntry (ok : early p a) :
    (cmd p).action = .vet ∧ Configuration.eligible (cmd p) ∧ mains p = 1 ∧
    ∃ k, selected p = some k ∧ a.inspected = some k := by
  simp only [early,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨key,hit⟩ := Option.isSome_iff_exists.mp ok.1.2
  exact ⟨ok.1.1.1,ok.1.1.2,by simp [mains,hit],key,hit,ok.2.trans hit⟩

theorem complete (ok : ready p a) :
    ∃ k, a.inspected = some k ∧ k.globals = Selection.declarations p.input ∧
      k.pages = p.input.files.files.map (·.1.file) ∧
      k.cmd = Requests.project (cmd p) ∧ k.host = p.input.host ∧
      Raw.ready p.input.files.project p.input.answers ∧
      Raw.entry p.input.request p.input.files p.input.answers = some k.main := by
  obtain ⟨_,_,_,k,hit,verified⟩ := selectedEntry (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨gs,files,flags,system,_,entry⟩ := Selection.exactKey hit
  exact ⟨k,verified,gs,files,flags,system,(Selection.origin hit).1,entry⟩

theorem noMissing (ok : ready p a) {k} (got : a.inspected = some k)
    {u : Catalog.Unit} {f : Catalog.File} {d}
    (pkg : u ∈ p.input.files.project.units) (file : f ∈ u.files)
    (item : d ∈ f.entries) (yes : Catalog.active p.input.answers d.path = some true) :
    d.item.site ∈ k.globals := by
  obtain ⟨_,_,_,_,hit,verified⟩ := selectedEntry (Bool.and_eq_true_iff.mp ok).1
  cases verified.symm.trans got
  exact (Selection.active hit).mpr ⟨u,pkg,f,file,d,item,yes,rfl⟩

theorem runtimeMatch (ok : ready p a) (required : p.runtime ≠ []) :
    supported p ∧ (p.runtime.map Prod.fst).Nodup ∧ a.reviewed = some p.runtime := by
  have pass := (Bool.and_eq_true_iff.mp ok).2
  simpa [late,required,and_assoc] using pass

def explain (p : Project) (a : Audit) : Reason :=
  if mains p != 1 then ("No unique resolved executable entry",none)
  else if !(early p a) then ("Entry or active source checks missing for this configuration",none)
  else ("Runtime startup profile or source identity unconfirmed",none)

theorem message (p a) : (explain p a).1 ≠ "" := by
  unfold explain
  split <;> first | decide | split <;> decide

end Practical.Verdicts.Startup
