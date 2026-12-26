import P3GeneralDebtFrame
import P3GeneralTraceCoverage

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
open PartC Lifetime Agreement
open Contracts (Kind Demand Promise Component Summary)
set_option autoImplicit false
open Loans

open Control General.Reference

def certified (s : Contracts.Summary) (f : Frame) :=
  complete s f && close (receipts s f) f.later == some []

def validated (r : Report) :=
  r.frames.all fun x => x.unit.summary.all fun s => certified s x.frame

def Claim (x : Sample) :=
  ∀ s, x.unit.summary = some s →
    Holds s x.frame ∧ accounts s x.frame [] ∧
    ∀ o, x.frame.flag = some o → o.call = x.site.id.call ∧
      o.activation = x.site.id.serial ∧ o.result.life = .local x.site.id.serial

theorem each {pkg fuel r} (ran : review pkg fuel = some r) (valid : validated r)
    {x} (mem : x ∈ r.frames) : Claim x := by
  intro s declared
  have ok := List.all_eq_true.mp valid x mem
  simp only [declared,Option.all_some,certified,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨a,b,c,auth,guardId⟩ := witnessed ran mem
  exact ⟨semantic ok.1 ⟨a,b,c⟩ auth,paid ok.2,guardId⟩

-- One receipt carries both the command observation and all call
-- frames. The guard is tied to the chosen activation, even for two
-- calls of one declaration with different results.
theorem allCalls {api required host req fuel r}
    (ran : check api required host req fuel = some r) (valid : validated r) :
    Surface.confirm api required host req fuel = some r.receipt.answer ∧
    ∃ pkg, fromSource host req = some pkg ∧
      Safety.Proper (labels (project pkg)) (Flow.Entry (project pkg).machine) ∧
      ∃ zs, walk (project pkg) fuel (beginAt pkg) = some (zs,r.receipt.answer) ∧
        (calls pkg zs).length = r.frames.length ∧
        ∀ i ∈ calls pkg zs, ∃ x ∈ r.frames, measure pkg zs i = some x ∧
          x.unit ∈ pkg.units ∧ x.unit.sig.head.key = x.site.declaration ∧ Claim x := by
  obtain ⟨⟨pkg,src,run⟩,same⟩ := checked ran
  obtain ⟨zs,replay,counted,every⟩ := everyPosition run
  refine ⟨same,pkg,src,(reviewed run).2.1,zs,replay,counted,?_⟩
  intro i pos
  obtain ⟨x,mem,call⟩ := every _ pos
  obtain ⟨member,bound,_⟩ := observedCall run mem
  exact ⟨x,mem,call,member,bound,each run valid mem⟩


end Production.Standard.General.History.SourcePlace.Calls.Replay.Accounting
