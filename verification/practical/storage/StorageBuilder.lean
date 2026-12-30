import StorageResize
import P3GeneralRowRetry

namespace Practical.Storage.Builder
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Resolved.Core.Transfer.Lists
set_option autoImplicit false

-- Run the source operation on every admitted allocator response. Capture
-- the ticket change separately from its address. No successful store,
-- resulting inventory or completeness of construction is a premise.
theorem next {s : State} {w : Window} {answer}
    (entry : s.valid) (row : Incoming s.heap s.outer s.rows w) (allow : Allowed s answer) :
    (attempt s w answer = some (false,s) ∧ answer = none ∧
      s.rows.length*16 = s.block.bits.length ∧ Production.Authority.CanEnd s.heap w) ∨
    ∃ k t, attempt s w answer = some (true,k) ∧ Accepted s w k ∧ w.owner = some t ∧
      k.rows = s.rows ++ [Standard.Flow.successor w t] ∧
      ∀ a : AccessPath, sameAllocation w.base a.allocation.base → a.current s.heap →
        ¬a.current k.heap ∧ ∀ i n, ¬a.read k.heap i n := by
  by_cases yes : s.need ≤ s.block.bits.length ∨ answer.isSome
  · obtain ⟨k,made,ok⟩ := proceed entry row allow yes
    obtain ⟨t,token,eq⟩ := ok.2.2.2.1
    have own := (ok.1.owned (Standard.Flow.successor w t) (by rw [eq];simp)).1.1
    obtain ⟨u,id,post⟩ := own.2.2.1
    obtain ⟨v,hid,pre⟩ := row.full.1.2.2.1
    have tid : u = t+1 := Option.some.inj id.symm
    cases token.symm.trans hid
    refine .inr ⟨k,t,made,ok,token,eq,?_⟩
    intro a same current
    have key : origin a.allocation.base = w.base :=
      Eq.trans (by simp [origin,same.1,same.2] : origin a.allocation.base = origin w.base)
        (root_eq row.full.1)
    have no : ¬a.current k.heap := by
      intro newer
      have e := newer.trans current.symm
      rw [key,pre] at e
      change k.heap.shared.owners.lookup w.base = some u at post
      rw [post] at e
      have clash := Option.some.inj e
      omega
    exact ⟨no,fun _ _ read => no read.1⟩
  · have short := (Resolved.Core.Transfer.Lists.required entry).2.mp (Nat.lt_of_not_le (fun le => yes (.inl le)))
    cases answer with
    | some key => exact (yes (.inr rfl)).elim
    | none => exact .inl ⟨refused entry short _,rfl,short,row.full⟩

inductive Prefix : State → List Window → State → Prop
  | done (s) : Prefix s [] s
  | push {s w answer ok k xs last}
      (row : Incoming s.heap s.outer s.rows w) (allow : Allowed s answer)
      (took : attempt s w answer = some (ok,k)) (rest : Prefix k xs last) :
      Prefix s (if ok then w::xs else xs) last

theorem initialized {s k xs} (run : Prefix s xs k) (entry : s.valid) :
    k.valid ∧ k.rows.map Window.base = s.rows.map Window.base ++ xs.map Window.base ∧
    (∀ w ∈ s.rows, w ∈ k.rows ∧
      k.heap.shared.objects.lookup w.base = s.heap.shared.objects.lookup w.base) := by
  induction run with
  | done => exact ⟨entry,by simp,fun w mem => ⟨mem,rfl⟩⟩
  | @push s w answer ok k xs last row allow took rest ih =>
    have post := transition entry row allow took
    cases ok with
    | false =>
      have eq : k = s := post.1
      subst k
      exact ih entry
    | true =>
      change Accepted s w k at post
      obtain ⟨valid,order,old⟩ := ih post.1
      obtain ⟨t,_,eq⟩ := post.2.2.2.1
      refine ⟨valid,?_,?_⟩
      · simp [order,eq,Standard.Flow.successor]
      intro u mem
      have kept := old u (by rw [eq];exact List.mem_append_left _ mem)
      exact ⟨kept.1,kept.2.trans (post.2.2.2.2.2.2.1 u mem)⟩

theorem prefix_slot {s k xs i w} (run : Prefix s xs k) (entry : s.valid)
    (slot : k.rows[i]? = some w) (binder route) :
    (i+1)*16 ≤ k.block.bits.length ∧ physical w = some (cell k.block i) ∧
    active k.heap (title binder route w) ∧ (selected k.heap (title binder route w)).life
      (idOf (title binder route w)) = .live := by
  have final := (initialized run entry).1
  have inRange := List.getElem?_eq_some_iff.mp slot
  have ready : active k.heap (title binder route w) :=
    held (final.owned w (List.mem_of_getElem? slot)).1.1 _ _
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right 16 inRange.choose) final.shape.1,
    final.packed i w slot,ready,life_active ready⟩

end Practical.Storage.Builder
