import P3GeneralMixedClaims

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- Visit by position, even for a nested call to the same declaration.
theorem everyEntry {p n script r visits q e x} {pos : Nat}
    (all : AtCall p n script r visits)
    (atStep : (positions p n (beginAt p script))[pos]? = some (q,e))
    (call : invocation q = some x) :
    ∃ j : Nat, ∃ z, visits[j]? = some z ∧ z.site = x ∧
      Recovered p ((r.trace.events.map Prod.fst).drop pos) z ∧ Replay.Accounting.Claim z := by
  let zs := positions p n (beginAt p script)
  have inside : pos ∈ calls zs := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp atStep).choose,?_⟩
    simp [zs,atStep,call]
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨len,each⟩ := all
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  change j < (calls (positions p n (beginAt p script))).length at lt
  rw [len] at lt
  have atVisit := List.getElem?_eq_getElem (l := visits) lt
  refine ⟨j,_,atVisit,?_,(each j).2 pos _ found atVisit⟩
  have measured : measure zs pos = some visits[j] := by
    have eq := (each j).1
    rw [show (calls (positions p n (beginAt p script)))[j]? = some pos from found,atVisit] at eq
    exact eq
  unfold measure zs at measured
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp atStep).choose,
    (List.getElem?_eq_some_iff.mp atStep).choose_spec] at measured
  obtain ⟨target,seen,measured⟩ := Option.bind_eq_some_iff.mp measured
  rw [call] at seen
  cases seen
  obtain ⟨_,_,measured⟩ := Option.bind_eq_some_iff.mp measured
  obtain ⟨⟨_,_,_⟩,_,measured⟩ := Option.bind_eq_some_iff.mp measured
  obtain ⟨_,_,measured⟩ := Option.bind_eq_some_iff.mp measured
  exact (congrArg Replay.Sample.site (Option.some.inj measured)).symm

structure Record where
  observations : List Observation
  visits : List (List Replay.Sample)

def collect (host : Platform) (req : Production.Origins.Prepared) (fuel : Nat) : Option Record := do
  let p ← read host req
  let rs ← report p fuel
  let vs ← p.plans.mapM (frames p fuel)
  return ⟨rs,vs⟩

def Joined (p : Program) (n : Nat) (log : Record) :=
  p.plans.length = log.observations.length ∧ p.plans.length = log.visits.length ∧
  ∀ (i : Nat) script, p.plans[i]? = some script →
    ∃ r vs, log.observations[i]? = some r ∧ log.visits[i]? = some vs ∧
      attempt p n script = some r ∧ AtCall p n script r vs

theorem integrated {host req n log} (hit : collect host req n = some log) :
    review host req n = some log.observations ∧ ∃ p, read host req = some p ∧
      Safety.Proper (labels p) (Flow.Entry (machine p)) ∧ Joined p n log := by
  obtain ⟨p,front,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rs,ran,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨vs,visits,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  obtain ⟨all,len,ordered⟩ := everyPlan ran
  obtain ⟨count,atIndex⟩ := Origins.position visits
  refine ⟨by simp [review,front,ran],p,front,proper all,len,count,?_⟩
  intro i script chosen
  have bound := (List.getElem?_eq_some_iff.mp chosen).choose
  have outcome := List.getElem?_eq_getElem (l := rs) (len ▸ bound)
  have position := List.getElem?_eq_getElem (l := vs) (count ▸ bound)
  have one := ordered i
  have two := atIndex i
  rw [chosen,outcome] at one
  rw [chosen,position] at two
  exact ⟨_,_,outcome,position,one,perCall chosen one two⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
