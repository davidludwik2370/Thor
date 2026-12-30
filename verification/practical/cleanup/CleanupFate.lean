import CleanupOnce

namespace Practical.Cleanup.Settlement
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Pure.Settlement
open Practical.Storage
variable {m : Machine} {locate : Resolve m} {q k : Config m} {xs : List Row}
open History.SourcePlace.Calls.Replay

-- Reconstruct the running account, including the fresh generation
-- actually issued at every relocation. No user-supplied paid set.
theorem counted {plan : Review.Plan m} {h n before log}
    (ok : Review.check plan h n q before)
    (ran : Safety.Recorded plan.labels q log k) :
    ∃ after, ledger h before log = some after ∧
      Review.check plan h (n-log.length) k after := by
  induction ran generalizing before n with
  | nil => exact ⟨before,rfl,ok⟩
  | @cons q e tail last hit _ _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨i,eq⟩ := hit
      have pass := Review.choices ok i
      simp only [Review.test,eq,Bool.and_eq_true] at pass
      cases change : Review.charge plan h q before e with
      | none => rw [change] at pass; simp at pass
      | some ds =>
        rw [change] at pass
        obtain ⟨after,paid,more⟩ := ih (before := ds) (n := n) pass.2
        refine ⟨after,?_,by simpa using more⟩
        rw [ledger]
        apply Option.bind_eq_some_iff.mpr
        exact ⟨ds,change,paid⟩

inductive Outcome where
  | released (which : Ref)
  | returned (which : Ref)
  deriving DecidableEq

-- Transfers preserve the physical debt. Only a real release ends it.
def follow : List Row → Ref → Option Outcome
  | [],a => some (.returned a)
  | r::rs,a => match r.op with
    | some (.release w) =>
      if a = origin w.base then some (.released a) else follow rs a
    | some (.relocate w) =>
      if a = origin w.base then (Origins.issued r).bind fun v => follow rs (origin v.base)
      else follow rs a
    | _ => follow rs a

def arrived (endState : Pure.Ledger) (site : Site) (rs : List Row) (a : Ref) :=
  (∃ b, follow rs a = some (.released b) ∧ b ∈ endsOf rs) ∨
  ∃ b, follow rs a = some (.returned b) ∧ Pure.Debt.mk b site ∈ endState

theorem liveDebt {h log before after} (done : ledger h before log = some after)
    {d : Pure.Debt} (due : d ∈ before) :
    arrived after d.atName (log.map Prod.fst) d.generation := by
  induction log generalizing d before with
  | nil =>
    cases done
    exact .inr ⟨_,rfl,due⟩
  | cons pair rest ih =>
    obtain ⟨r,names⟩ := pair
    obtain ⟨ds,atRow,tail⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,_,updated⟩ := Option.bind_eq_some_iff.mp atRow
    obtain ⟨mid,change,binds⟩ := Option.bind_eq_some_iff.mp updated
    cases binds
    have next (b) (inMid : b ∈ mid) := ih tail (d := b) (keeps (names := names) inMid)
    have carry (a) (eq : follow (r :: rest.map Prod.fst) d.generation =
        follow (rest.map Prod.fst) a) (pending : Pure.Debt.mk a d.atName ∈ mid) :
        arrived after d.atName (r :: rest.map Prod.fst) d.generation := by
      rcases next _ pending with ⟨b,paid,there⟩|⟨b,back,here⟩
      · obtain ⟨e,inside,used⟩ := List.mem_filterMap.mp there
        exact .inl ⟨b,eq.trans paid,List.mem_filterMap.mpr ⟨e,.tail _ inside,used⟩⟩
      · exact .inr ⟨b,eq.trans back,here⟩
    unfold Origins.update at change
    split at change
    · rename_i w paid
      cases change
      by_cases same : d.generation = origin w.base
      · exact .inl ⟨d.generation,by simp [follow,paid,same],
          List.mem_filterMap.mpr ⟨r,.head _,by simp [retired,paid,same]⟩⟩
      · exact carry _ (by simp [follow,paid,same]) (Pure.discharge.mpr ⟨due,same⟩)
    · rename_i w move
      obtain ⟨v,issued,change⟩ := Option.bind_eq_some_iff.mp change
      cases change
      by_cases same : d.generation = origin w.base
      · exact carry (origin v.base) (by simp [follow,move,same,issued]) (Pure.carried due same v)
      · exact carry d.generation (by simp [follow,move,same])
          (List.mem_map.mpr ⟨_,due,by simp [same]⟩)
    · cases change
      exact carry d.generation (by rw [follow]; split <;> first | rfl | grind) due

theorem binding {h log before after n r names rest site w}
    (done : ledger h before log = some after)
    (place : log.drop n = (r,names)::rest) (seen : (site,w) ∈ names) :
    arrived after site (rest.map Prod.fst) (origin w.base) := by
  induction n generalizing log before with
  | zero =>
    rw [List.drop_zero] at place
    subst log
    obtain ⟨ds,current,tail⟩ := Option.bind_eq_some_iff.mp done
    exact liveDebt tail (newName (recorded current) seen)
  | succ n ih =>
    cases log with
    | nil => simp at place
    | cons pair rest =>
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp done
      exact ih tail (by simpa using place)

end Practical.Cleanup.Settlement
