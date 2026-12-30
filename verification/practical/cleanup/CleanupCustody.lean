import CleanupSettlement
import P3GeneralSpecCustody

namespace Practical.Cleanup.Custody
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Agreement Publication
open Spec.Custody
variable {m : Machine} {plan : Review.Plan m} {q k last : Config m} {entry : Heap}
variable {edits later : Safety.Trace} {n i : Nat} {vs : List Value} {ds : Pure.Ledger}

def escaping (c : Proposal) := (deliver c).owners.map Pure.Delivery.original

theorem paid {c : Proposal} (ok : Ready entry last.1 vs ds c)
    (d : Pure.Debt) (mem : d ∈ ds) :
    ∃ w ∈ escaping c, w.base = d.generation ∧ w.owns last.1.shared := by
  obtain ⟨w,inside,same⟩ := ok.paid.named d mem
  obtain ⟨l,h,rfl⟩ := List.mem_map.mp inside
  have owns := (ok.paid.inside l h).2
  exact ⟨_,List.mem_map_of_mem h,(Storage.root_eq owns).symm.trans same,owns⟩

-- An edge supplies its starting account. The checker determines the
-- end of the edit, the remaining obligations and the final output.
def tracks (ds : Pure.Ledger) (ws : List Window) :=
  ws.all fun w => ds.any fun d => d.generation == origin w.base

theorem due {ws} (ok : tracks ds ws) {w} (seen : w ∈ ws) :
    ∃ d ∈ ds, d.generation = origin w.base := by
  simp only [tracks,List.all_eq_true,List.any_eq_true,beq_iff_eq] at ok
  exact ok _ seen

theorem receipts {c : Proposal} {after} (run : Safety.Recorded plan.labels q edits last)
    (ok : Ready entry last.1 vs after c) (record : Pure.Tracked entry ds edits after)
    {ws} (found : tracks ds ws) {w} (inside : w ∈ ws) :
    owed q.1 (edits.map Prod.fst) (escaping c) (origin w.base) := by
  obtain ⟨d,mem,eq⟩ := due found inside
  unfold owed
  rw [← eq,(chain (Safety.segment run)).2]
  exact Pure.Settlement.outstanding record (paid (last := last) ok) d mem

theorem append {labels : Safety.Labels m} (a : Safety.Recorded labels q edits k)
    (b : Safety.Recorded labels k later last) :
    Safety.Recorded labels q (edits ++ later) last := by
  induction a with
  | nil => exact b
  | cons hit legit _ ih => exact .cons hit legit (ih b)

theorem edited {a b : Spec.Custody.Inventory} {pos count inserted removed}
    (before : valid q.1 a) (after : valid k.1 b)
    (shape : a.descriptor = b.descriptor ∧ a.storage = b.storage ∧ a.capacity = b.capacity)
    (editAt : edit a.items pos count inserted = some (b.items,removed))
    (ok : Review.check plan entry n q ds)
    (change : Safety.Recorded plan.labels q edits k)
    (rest : Safety.Recorded plan.labels k later last)
    (done : perform m last.1 (m.next last.2 i) = .inl (.returned vs))
    (old : tracks ds removed)
    (new : (History.SourcePlace.Calls.Replay.ledger entry ds edits).any (fun next => tracks next inserted)) :
    ∃ c, plan.output last vs = some c ∧ replacement a b pos count inserted q.1
      (edits.map Prod.fst) (later.map Prod.fst) (escaping c) := by
  obtain ⟨mid,step,more⟩ := Settlement.counted ok change
  rw [step] at new
  have run := append change rest
  obtain ⟨auth,charges,recorded,exit⟩ := Review.activation ok run
  obtain ⟨c,found,proof⟩ := Review.exit exit done
  obtain ⟨_,out,final,atEnd⟩ := Review.activation more rest
  obtain ⟨other,chosen,accepted⟩ := Review.exit atEnd done
  cases found.symm.trans chosen
  have joined := (chain (Safety.segment run)).1
  have atEdit := (chain (Safety.segment change)).2
  rw [List.map_append] at joined auth
  refine ⟨c,found,joined,auth,before,atEdit.symm ▸ after,shape.1,shape.2.1,shape.2.2,
    removed,editAt,?_,?_⟩
  · intro w member
    rw [← List.map_append]
    exact receipts run (ready proof) recorded old member
  · intro w member
    rw [atEdit]
    exact receipts rest (ready accepted) final (ws := inserted) new member

-- The same result discharges a summary's obligations on the actual
-- remaining path. A guard cannot substitute the other outcome's debts.
theorem continuation {summary f} (ok : Review.check plan entry n q ds)
    (rest : Safety.Recorded plan.labels q later last)
    (done : perform m last.1 (m.next last.2 i) = .inl (.returned vs))
    (here : f.after = q.1) (actual : f.later = later.map Prod.fst)
    (tracked : ∀ debt ∈ Agreement.receipts summary f, ∃ d ∈ ds, d.generation = debt.generation) :
    ∃ c, plan.output last vs = some c ∧ settlement summary f (escaping c) := by
  obtain ⟨_,after,recorded,exit⟩ := Review.activation ok rest
  obtain ⟨c,found,proof⟩ := Review.exit exit done
  refine ⟨c,found,?_⟩
  intro debt seen
  obtain ⟨d,mem,eq⟩ := tracked debt seen
  unfold owed
  rw [here,actual,(chain (Safety.segment rest)).2,← eq]
  exact Pure.Settlement.outstanding recorded (paid (last := last) (ready proof)) d mem

end Practical.Cleanup.Custody
