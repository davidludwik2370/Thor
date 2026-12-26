import P3GeneralSurface

namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

-- A source instance keeps its declaration site while the environment
-- of values differentiates instances. No staged formal survives in
-- the runtime parameter list.
theorem instantiatedAt {h : Header} {key : Callee} {t entry d children stage}
    (hit : instanceBody t entry h key stage = some (d,children)) :
    d.head.key = key ∧ d.head.key.1 = h.head.key.1 ∧
    d.head.key.2.map Prod.fst = h.staged ∧
    ∀ f ∈ d.head.inputs, f.name ∉ h.staged := by
  simp [instanceBody,Option.bind_eq_some_iff,guard] at hit
  obtain ⟨vs,known,_,_,result⟩ := hit
  have head : d.head = h.instantiated key := by
    split at result <;> simp [Option.bind_eq_some_iff] at result
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := result
      subst d
      rfl
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := result
      subst d
      rfl
  rw [head]
  simp [bindings,guard] at known
  split at known
  · rename_i ok
    simpa [Header.instantiated,Header.runtime] using ok
  · contradiction

-- More discovery steps never replace a finished answer. This holds
-- even when retained declarations refer to each other recursively.
theorem discovered {n : Nat} {net : Lexical.Network} {ds keys all stage}
    (hit : discover stage n net ds keys = some all) (more : Nat) :
    discover stage (n + more) net ds keys = some all := by
  induction n generalizing net ds keys with
  | zero =>
    simp only [discover] at hit
    split at hit
    · rename_i done
      have empty : (keys.eraseDups.filter fun k => !ds.any (fun d => d.head.key == k)).isEmpty := by
        apply List.isEmpty_iff.mpr
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro k mem
        obtain ⟨old,miss⟩ := List.mem_filter.mp mem
        simp [List.all_eq_true.mp done k (List.mem_eraseDups.mp old)] at miss
      rw [Nat.zero_add]
      cases more with
      | zero => simp [discover,done,hit]
      | succ => simp [discover,empty,hit]
    · contradiction
  | succ n ih =>
    rw [Nat.succ_add,discover]
    rw [discover] at hit
    simp only at hit ⊢
    split at hit
    · rename_i empty
      simp [empty,hit]
    · rename_i nonempty
      obtain ⟨xs,got,step⟩ := Option.bind_eq_some_iff.mp hit
      simp only [nonempty]
      exact Option.bind_eq_some_iff.mpr ⟨xs,got,ih step⟩
end Production.Standard.General.Reference.Surface
