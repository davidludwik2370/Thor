import P3GeneralLoanFrame
import P3GeneralTraceCoverage

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
open PartC Lifetime Agreement
open Contracts (Kind Demand Promise Component Summary)
set_option autoImplicit false

open Control General.Reference

def accepted (r : Report) : Bool :=
  r.frames.all fun x => x.unit.summary.all (fun s => screen s x.frame)

def Evidence (x : Sample) :=
  ∀ s, x.unit.summary = some s → Holds s x.frame ∧ receipts s x.frame = []

theorem allFrames {pkg fuel r} (ran : review pkg fuel = some r) (admitted : accepted r)
    {x} (mem : x ∈ r.frames) : Evidence x := by
  intro s declared
  have ok := List.all_eq_true.mp admitted x mem
  rw [declared] at ok
  obtain ⟨a,b,c,auth,_⟩ := witnessed ran mem
  exact ⟨holds ok ⟨a,b,c⟩ auth,(noReceipts ok).1⟩

-- Quantify over positions of calls in the source execution. There
-- is no premise here that another analysis verified any contracts.
theorem completeVisits {api required host req fuel r}
    (ran : check api required host req fuel = some r) (admitted : accepted r) :
    Surface.confirm api required host req fuel = some r.receipt.answer ∧
    ∃ pkg, fromSource host req = some pkg ∧
      ∃ zs, walk (project pkg) fuel (beginAt pkg) = some (zs,r.receipt.answer) ∧
        (calls pkg zs).length = r.frames.length ∧
        ∀ i ∈ calls pkg zs, ∃ x ∈ r.frames, measure pkg zs i = some x ∧
          x.unit ∈ pkg.units ∧ x.unit.sig.head.key = x.site.declaration ∧ Evidence x := by
  obtain ⟨⟨pkg,src,run⟩,same⟩ := checked ran
  obtain ⟨zs,replay,counted,every⟩ := everyPosition run
  refine ⟨same,pkg,src,zs,replay,counted,?_⟩
  intro i pos
  obtain ⟨x,mem,call⟩ := every _ pos
  obtain ⟨member,bound,_⟩ := observedCall run mem
  exact ⟨x,mem,call,member,bound,allFrames run admitted mem⟩


end Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
