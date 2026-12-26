import P3GeneralStage

namespace Practical.Stage.Image
open PartC Production Standard Standard.General Standard.General.Staging
set_option autoImplicit false

variable {v : Staging.Image} {h k u t : Heap} {m n : Graph.Moved} {x y : Value}

theorem payload (ok : Rebuild v h k m x) :
    x.ty = v.value.ty ∧ x.bits = v.value.bits ∧
    x.references.map Prod.fst = v.value.references.map Prod.fst ∧
    ∀ pair ∈ v.cells, ∃ got, k.shared.objects.lookup (Graph.moved m pair.1) = some got ∧
      got.ty = pair.2.ty ∧ got.bits = pair.2.bits ∧
      got.references = pair.2.references.map (fun e => (e.1,Graph.moved m e.2)) := by
  rw [ok.root]
  refine ⟨rfl,rfl,by simp [Graph.rewriteValue,List.map_map,Function.comp_def],?_⟩
  intro pair mem
  exact ⟨Graph.rewriteValue m pair.2,
    ok.entries _ (List.mem_map_of_mem (f := fun p => (Graph.moved m p.1,Graph.rewriteValue m p.2)) mem),
    rfl,rfl,rfl⟩

theorem endpoint (ok : Rebuild v h k m x) {e r route} (root : e ∈ v.value.references)
    (walk : Graph.path v.cells e.2 route = some r) :
    Graph.path (Graph.rewriteCells m v.cells) (Graph.moved m e.2) route =
      some (Graph.moved m r) ∧
    (Graph.moved m r).offset = r.offset ∧
    h.next ≤ (Graph.moved m r).generation ∧ (Graph.moved m r).generation < k.next := by
  have known := Graph.follows ok.closed (ok.known _ root) walk
  obtain ⟨p,mem,eq,off⟩ := Graph.address (ok.closed.move known)
  obtain ⟨lower,upper,_⟩ := ok.fresh.range _ mem
  exact ⟨by rw [Staging.path ok root,walk]; rfl,off,eq ▸ lower,eq ▸ upper⟩

-- Reuse an image, not a runtime address. Arbitrary offsets and paths
-- in the second image, including an entirely different root reference.
theorem separate (a : Rebuild v h k m x) (b : Rebuild v u t n y)
    (order : k.next ≤ u.next) {e f left right r s}
    (root : e ∈ v.value.references) (other : f ∈ v.value.references)
    (first : Graph.path v.cells e.2 left = some r)
    (second : Graph.path v.cells f.2 right = some s) :
    ¬sameAllocation (Graph.moved m r) (Graph.moved n s) := by
  have low := (endpoint a root first).2.2.2
  have high := (endpoint b other second).2.2.1
  exact fun eq => Nat.ne_of_lt (Nat.lt_of_lt_of_le low (Nat.le_trans order high)) eq.2

theorem first_stays (a : Rebuild v h k m x) (b : Rebuild v k t n y)
    {pair} (mem : pair ∈ m) :
    ∃ ticket, t.shared.owners.lookup pair.2 = some ticket ∧
      t.shared.objects.lookup pair.2 = k.shared.objects.lookup pair.2 := by
  obtain ⟨obj,owner⟩ := b.retained _ (a.fresh.range _ mem).2.1
  obtain ⟨ticket,saved⟩ := a.owned _ mem
  exact ⟨ticket,owner.trans saved,obj⟩

end Practical.Stage.Image
