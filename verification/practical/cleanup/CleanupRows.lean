import CleanupSettlement
import StorageBuilder
import StorageArena
import P3GeneralRowOwners

namespace Practical.Cleanup.Rows
open PartC Production Production.Standard Production.Standard.Contracts
open Production.Standard.General hiding origin
open Contracts.Rows Contracts.Containers Resolved.Core.Transfer
open Practical.Storage
set_option autoImplicit false

def ids (ws : List Window) := ws.map fun w => origin w.base

theorem once {h ws k} (ran : Releases h ws k) :
    (ids ws).Nodup ∧ ∀ w ∈ ws, (ids ws).count (origin w.base) = 1 ∧ ¬live k.shared w.base := by
  have distinct : (ids ws).Nodup := by
    have no := (independent ran).2
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ no
    intro x y ne eq
    have first := congrArg Ref.object eq
    have second := congrArg Ref.generation eq
    exact ne ⟨first,second⟩
  refine ⟨distinct,?_⟩
  intro w mem
  exact ⟨Settlement.count_one distinct (List.mem_map_of_mem mem),
    fun seen => ((remaining ran w.base).mp seen).2 _ mem ⟨rfl,rfl⟩⟩

def close (h : Heap) (ws : List Window) := dropRows h ws

theorem closeAll {h ws} (ready : ∀ w ∈ ws, Authority.CanEnd h w)
    (apart : ws.Pairwise fun a b => ¬sameAllocation a.base b.base) :
    Releases h ws (close h ws) := by
  obtain ⟨k,trace⟩ := canDrain ready apart
  rw [released trace] at trace
  exact trace

theorem appendOuter {h ws k} (ran : Releases h ws k) {w} (ok : Authority.CanEnd k w) :
    Releases h (ws ++ [w]) (retire k w.base) := by
  induction ran with
  | nil => exact .next ok (.nil _)
  | next owner _ ih => exact .next owner (ih ok)

-- A partial build may stop after any number of successful additions,
-- including a refused retry. No capacity slot past the prefix is paid.
theorem construction {s k inputs block} (run : Builder.Prefix s inputs k)
    (valid : s.valid) (back : k.outer = some block)
    (clear : freeOfLoans k.heap.shared block.base) :
    k.rows.map Window.base = s.rows.map Window.base ++ inputs.map Window.base ∧
    Releases k.heap k.rows (close k.heap k.rows) ∧
    Authority.CanEnd (close k.heap k.rows) block ∧
    Releases k.heap (k.rows ++ [block]) (retire (close k.heap k.rows) block.base) ∧
    (ids (k.rows ++ [block])).Nodup := by
  obtain ⟨state,eq,_⟩ := Builder.initialized run valid
  unfold Lists.State.valid at state
  rw [back] at state
  have table := Lists.table state clear
  obtain ⟨sep,apart⟩ := List.pairwise_cons.mp table.separate
  have ran := closeAll table.elements apart
  have last := unaffected ran block table.ready (fun w mem same =>
    sep w mem ⟨same.1.symm,same.2.symm⟩)
  have all := appendOuter ran last
  exact ⟨eq,ran,last,all,(once all).1⟩

theorem unallocated {s k inputs} (run : Builder.Prefix s inputs k)
    (valid : s.valid) (vacant : k.outer = none) :
    k.rows = [] ∧ s.rows = [] ∧ inputs = [] ∧ Releases k.heap k.rows k.heap := by
  obtain ⟨state,eq,_⟩ := Builder.initialized run valid
  have empty := state.backing
  rw [vacant] at empty
  change k.block = Space.vacant at empty
  have size := state.shape.1
  rw [empty] at size
  change k.rows.length * 16 ≤ 0 at size
  have none : k.rows = [] := List.length_eq_zero_iff.mp (by omega)
  rw [none] at eq ⊢
  simp at eq
  exact ⟨rfl,eq.1,eq.2,.nil _⟩

theorem actual {h outer rows p s d}
    (seen : Resolved.Core.Nested.owners h outer = some rows)
    (checked : Checked p s d) (kind : d.clause.kind = .drain) (absent : d.destination = none) :
    let k := applyTable h outer rows (s.actions d.input.binder)
    Releases h rows k ∧ Authority.CanEnd k outer ∧
    ∀ w ∈ rows, (ids rows).count (origin w.base) = 1 ∧ ¬live k.shared w.base := by
  have ran := (Resolved.Core.Nested.checkedDrain seen checked kind absent).2
  obtain ⟨order,owns,_⟩ := Resolved.Core.Nested.drainAliases seen checked kind absent
  rw [order] at ran
  exact ⟨ran,owns,(once ran).2⟩

theorem conditional {h outer rows p s d}
    (seen : Resolved.Core.Nested.owners h outer = some rows)
    (checked : Checked p s d) (kind : d.clause.kind = .consume) (absent : d.destination = none) :
    let k := applyTable h outer rows (s.actions d.input.binder)
    let todo := if d.active (outcome s) then rows ++ [outer] else []
    Releases h todo k ∧ (ids todo).Nodup ∧
      (∀ r, live k.shared r ↔ live h.shared r ∧ ∀ w ∈ todo, ¬sameAllocation w.base r) := by
  have ran := checkedPlan checked (Resolved.Core.Nested.ownersIff.mp seen).2 (.inr kind) absent
  have good := checked.agrees
  simp [correct,kind,absent] at good
  rw [projection,good.2] at ran
  rw [good.2]
  cases guardEq : d.active (outcome s) <;>
    simp only [guardEq,Bool.false_eq_true,↓reduceIte,List.flatMap_cons,List.flatMap_nil,
      payload,List.append_nil] at ran ⊢ <;>
    exact ⟨ran,(once ran).1,remaining ran⟩

-- The stock includes the manager and every retained allocation.
theorem regions {h stack ws} (built : Regions.Builds h stack ws) :
    Releases h (Arena.owned stack) (Arena.after h ws) ∧ (ids ws).Nodup := by
  obtain ⟨_,eq,stock⟩ := Regions.linked built
  rw [eq]
  have ran := closeAll stock.titles stock.unique
  have same : close h ws = Arena.after h ws := by
    clear ran stock eq built
    induction ws generalizing h with
    | nil => rfl
    | cons w ws ih => exact ih (h := retire h w.base)
  exact ⟨same ▸ ran,(once ran).1⟩

end Practical.Cleanup.Rows
