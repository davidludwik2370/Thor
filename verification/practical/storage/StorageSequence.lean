import StorageHistory
import StorageCheckpoint

namespace Practical.Storage.Trace
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.Flow History
set_option autoImplicit false

variable {m : Machine} {locate : Resolve m} {q k : Config m} {xs : List Row} {a : AccessPath}

theorem older {h : Heap} (fresh : Fresh h) (start : active h a) :
    a.allocation.base.generation < h.next := by
  obtain ⟨_,v,found,_⟩ := start
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
  exact fresh (origin a.allocation.base,v) (by rw [eq];simp)

theorem permanent (run : Segment locate q xs k) (fresh : Fresh q.1) (past : Dead q.1 a) :
    Dead k.1 a := by
  induction run with
  | done => exact past
  | more tried ok _ ih =>
    obtain ⟨after,le,what⟩ := step (locate := locate) tried ok fresh past.1
    exact ih after ((transition (a := a) past.1 le what).1 past)

theorem lifetime (run : Segment locate q xs k) (fresh : Fresh q.1) (start : active q.1 a) :
    (preserved a.allocation.base xs ∧ active k.1 a) ∨
    ((∃ event ∈ xs, ends a.allocation.base event) ∧ Dead k.1 a) := by
  induction run with
  | done => exact .inl ⟨by simp [preserved],start⟩
  | @more first e rest last tried ok later ih =>
    have age := older fresh start
    obtain ⟨after,le,what⟩ := step (locate := locate) tried ok fresh age
    obtain ⟨cut,keep⟩ := (transition (a := a) age le what).2 start
    by_cases ended : ends a.allocation.base (row locate first e)
    · exact .inr ⟨⟨_,List.mem_cons_self,ended⟩,permanent later after (cut ended)⟩
    rcases ih after (keep ended) with ⟨safe,endLive⟩|⟨⟨op,mem,hit⟩,dead⟩
    · exact .inl ⟨by simpa [preserved] using And.intro ended safe,endLive⟩
    · exact .inr ⟨⟨op,List.mem_cons_of_mem _ mem,hit⟩,dead⟩

theorem captured (run : Segment locate q xs k) (fresh : Fresh q.1) (start : active q.1 a)
    {i n : Nat} (fit : i+n ≤ a.allocation.size) (split) :
    (a.read k.1 i n ↔ preserved a.allocation.base xs) ∧
    (permitsBranch [observe k.1 a] (observe k.1 a).key split ↔ preserved a.allocation.base xs) ∧
    (¬preserved a.allocation.base xs → ∀ es, observe k.1 a ∈ es →
      ¬permitsBranch es (observe k.1 a).key split) := by
  rcases lifetime run fresh start with ⟨saved,now⟩|⟨⟨op,mem,endsHere⟩,dead⟩
  · obtain ⟨ok,read⟩ := active_read now split
    exact ⟨iff_of_true (read i n fit) saved,iff_of_true ok saved,fun no => (no saved).elim⟩
  · have lost : ¬preserved a.allocation.base xs := fun p => p op mem endsHere
    have impossible : ∀ es, observe k.1 a ∈ es →
        ¬permitsBranch es (observe k.1 a).key split := by
      intro es occurs approved
      have denied := (dead_refuses dead).1
      have passed := live_iff.mpr (required occurs approved.2)
      change (selected k.1 a).life (idOf a) = .live at passed
      rw [denied] at passed
      contradiction
    exact ⟨iff_of_false ((dead_refuses dead).2 i n) lost,
      iff_of_false (impossible _ (List.mem_singleton_self _)) lost,fun _ => impossible⟩

-- Writes require both physical and lexical permission, regardless of the
-- effects of evaluating the right-hand side or any intervening calls.
theorem destination (run : Segment locate q xs k) (fresh : Fresh q.1) (start : active q.1 a)
    (perm : Standard.General.Authority) {i n} (fit : i+n ≤ a.allocation.size) :
    a.write perm k.1 i n ↔
      preserved a.allocation.base xs ∧ perm a.path = none ∧ a.allocation.mutable := by
  have ready := (captured run fresh start fit (fun _ _ _ => false)).1
  exact ⟨fun h => ⟨ready.mp ⟨h.1,h.2.2.2⟩,h.2.1,h.2.2.1⟩,
    fun h => ⟨(ready.mpr h.1).1,h.2.1,h.2.2,(ready.mpr h.1).2⟩⟩

-- Multiple spreads/zip operands refer to their own original storage,
-- even when the paths share a generation or the result is empty.
theorem operands (run : Segment locate q xs k) (fresh : Fresh q.1)
    (inputs : List AccessPath) (valid : ∀ b ∈ inputs, active q.1 b) :
    (∀ b ∈ inputs, b.read k.1 0 b.allocation.size) ↔
    (∀ b ∈ inputs, preserved b.allocation.base xs) := by
  have each (b) (mem : b ∈ inputs) := (captured run fresh (valid b mem)
    (show 0+b.allocation.size ≤ b.allocation.size by simp) (fun _ _ _ => false)).1
  exact ⟨fun passed b mem => (each b mem).mp (passed b mem),
    fun kept b mem => (each b mem).mpr (kept b mem)⟩

end Practical.Storage.Trace
