import P3GeneralProductBoundary

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

open Agreement Agreement.Activation
variable {p : Program} {n : Nat} {r : Report} {z : Visit}

-- The order of these frames is the order of invocation. The history
-- comes from stepping the very program used to resolve the contract.
structure Evidence (p : Program) (n : Nat) (r : Report) (zs : List (Point p)) : Prop where
  deterministic : linear (project p) n (beginAt p)
  trace : Replay.walk (project p) n (beginAt p) = some (zs,r.receipt.answer)
  events : r.receipt.events = zs.map (Replay.event (project p))
  normal : r.receipt.answer.result = .returned []
  settled : Pure.Tracked (beginAt p).1 [] r.receipt.events []
  capture : (calls p zs).mapM (measure p zs) = some r.frames
  checked : ∀ v ∈ r.frames, v.checked

theorem evidence (done : review p n = some r) : ∃ zs, Evidence p n r zs := by
  obtain ⟨_,det,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨zs,a⟩,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨final,paid,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases final with
  | cons => contradiction
  | nil =>
    obtain ⟨frames,captured,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,pass,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    exact ⟨zs,by simpa [guard,failure] using det,found,rfl,
      by simpa [guard,failure] using ok,Replay.tracked paid,captured,
      by simpa [guard,failure,List.all_eq_true] using pass⟩

theorem proper (done : review p n = some r) :
    Safety.Proper (Replay.labels (project p)) (Flow.Entry (project p).machine) := by
  obtain ⟨_,h⟩ := evidence done
  have trace := (Replay.walked h.trace).1
  have finished := (Recorded.exactTrace trace).1
  refine ⟨Control.closed (p := project p) (fun _ _ => rfl) h.deterministic finished,?_⟩
  rintro s xs t ⟨args,bs,_,begin⟩ run e tried
  have base : Replay.Remaining (p := project p) s := by
    change some (Flow.outside (m := (project p).machine) bs (beginAt p)) = some s at begin
    exact ⟨beginAt p,bs,n,_,_,(Option.some.inj begin).symm,h.deterministic,trace⟩
  exact (Replay.advance (Replay.allPrefixes base run) tried).1

def Visit.claim (z : Visit) :=
  Holds z.unit.ports.summary z.frame ∧ accounts z.unit.ports.summary z.frame []

theorem claimed (done : review p n = some r) (member : z ∈ r.frames) :
    (∃ i, Recovered p ((r.receipt.events.drop i).map Prod.fst) z) ∧ z.claim := by
  obtain ⟨zs,h⟩ := evidence done
  obtain ⟨j,step⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨len,each⟩ := Origins.position h.capture
  have lt := (List.getElem?_eq_some_iff.mp step).choose
  rw [← len] at lt
  have hit := each j
  rw [List.getElem?_eq_getElem lt,step,Option.bind_some] at hit
  have atCall := measured h.trace hit
  refine ⟨⟨(calls p zs)[j],?_⟩,?_⟩
  · rw [h.events,← List.map_drop,List.map_map]
    exact atCall
  obtain ⟨_,q,t,last,xs,ys,_,_,_,run,_,_,_,same,order⟩ := atCall
  have ok := h.checked _ member
  simp only [Visit.checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨Replay.Accounting.semantic ok.1 ?_ ?_,Replay.Accounting.paid ok.2⟩
  · obtain ⟨_,a,b,c,_⟩ := endpoints run
    rw [same]
    exact ⟨a,b,c⟩
  · rw [same]
    change authorized (xs ++ ys)
    rw [order]
    intro row mem
    obtain ⟨w,ins,rfl⟩ := List.mem_map.mp mem
    exact (Recorded.exactTrace (Replay.walked h.trace).1).2.1 _
      (List.mem_map_of_mem (List.mem_of_mem_drop ins))

end Production.Standard.General.History.SourcePlace.Calls.Products
