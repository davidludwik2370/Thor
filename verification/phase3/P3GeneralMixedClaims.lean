import P3GeneralMixedMeasure

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Agreement.Activation Replay.Accounting

variable {p : Program} {n : Nat} {script : Plan} {r : Observation} {i : Nat} {z : Replay.Sample}

-- The callee and caller share one heap. In particular the continuation
-- checked by the contract includes later row calls, growth and defers.
theorem discharge (chosen : p.plans[i]? = some script) (ran : attempt p n script = some r)
    {position : Nat} (atCall : measure (positions p n (beginAt p script)) position = some z)
    (ok : z.unit.summary.all (fun s => certified s z.frame)) :
    Recovered p ((r.trace.events.map Prod.fst).drop position) z ∧ Claim z := by
  have execution := (accounted ran).1
  have found := measured chosen execution atCall
  refine ⟨found,?_⟩
  obtain ⟨_,q,t,k,xs,ys,run,_,same,order⟩ := found
  obtain ⟨_,body,finish,later,_⟩ := endpoints run
  have auth := (Recorded.exactTrace (exactHistory execution).1).2.1
  have valid : authorized (xs ++ ys) := by
    rw [order]
    exact fun x mem => auth x (List.mem_of_mem_drop mem)
  intro s declared
  simp only [declared,Option.all_some,certified,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨semantic ok.1 ?_ ?_,paid ok.2,?_⟩
  · rw [same]; exact ⟨body,finish,later⟩
  · rw [same]; exact valid
  · rw [same]; exact fun _ flag => issued flag

def frames (p : Program) (fuel : Nat) (code : Plan) : Option (List Replay.Sample) := do
  let zs := positions p fuel (beginAt p code)
  let sample ← (calls zs).mapM (measure zs)
  guard (sample.all fun x => x.unit.summary.all fun s => certified s x.frame)
  return sample

def AtCall (p : Program) (n : Nat) (script : Plan) (r : Observation)
    (visits : List Replay.Sample) :=
  let zs := positions p n (beginAt p script)
  (calls zs).length = visits.length ∧ ∀ j : Nat,
    (calls zs)[j]?.bind (measure zs) = visits[j]? ∧
    ∀ (pos : Nat) (x : Replay.Sample), (calls zs)[j]? = some pos → visits[j]? = some x →
      Recovered p ((r.trace.events.map Prod.fst).drop pos) x ∧ Claim x

theorem perCall {visits} (chosen : p.plans[i]? = some script) (ran : attempt p n script = some r)
    (hit : frames p n script = some visits) : AtCall p n script r visits := by
  obtain ⟨xs,selected,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,valid,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  obtain ⟨len,ordered⟩ := Origins.position selected
  simp only [guard,failure] at valid
  refine ⟨len,fun j => ⟨ordered j,?_⟩⟩
  intro pos x entry present
  have pair := ordered j
  rw [entry,present] at pair
  have ok : visits.all (fun x => x.unit.summary.all fun s => certified s x.frame) := by
    simpa using valid
  exact discharge chosen ran pair (List.all_eq_true.mp ok x (List.mem_of_getElem? present))

end Production.Standard.General.History.SourcePlace.Calls.Mixed
