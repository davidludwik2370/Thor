import StorageDemands

namespace Practical.Storage.Views
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.General.Source.Raw.Objects
open Production.Standard.Flow History Agreement
set_option autoImplicit false

-- Flatten reborrows without ever regaining the owner's release right.
theorem flatten {a b} (chain : Own.Source.Forward a b) :
    b.descends a.localSlot ∧ b.epoch = a.epoch ∧
    ∃ offset, a.allocation.project offset b.allocation.size b.allocation.mutable = some b.allocation := by
  induction chain with
  | @first b s route lo n wr via =>
    unfold AccessPath.borrow Window.project at via
    split at via
    · rename_i ok
      cases via
      exact ⟨Or.inr (List.mem_cons_self ..),rfl,lo,by simp [Window.project,ok];exact ok.2⟩
    · contradiction
  | @next b c s route lo n wr _ via ih =>
    obtain ⟨lineage,token,i,first⟩ := ih
    have deep := Lifetime.preserves via lineage
    have epoch : c.epoch = b.epoch := by
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp via
      rfl
    refine ⟨deep,epoch.trans token,i+lo,?_⟩
    unfold AccessPath.borrow Window.project at via
    unfold Window.project at first ⊢
    split at via
    · rename_i inner
      cases via
      split at first
      · rename_i outer
        have fits : i+lo+n ≤ a.allocation.size := by omega
        have auth := outer.2 ∘ inner.2
        have eq := congrArg Window.base (Option.some.inj first)
        simp only [← eq]
        simp [Nat.add_assoc]
        exact ⟨by omega,auth⟩
      · contradiction
    · contradiction

theorem returned {m : Machine} {locate : Resolve m} {q k : Config m} {f : Agreement.Frame}
    {choices x b} (run : Segment locate q f.body k) (fresh : Fresh q.1) (out : f.after = k.1)
    (input : x ∈ f.inputs) (source : x.component ∈ choices) (ok : active q.1 x.path)
    (kept : Call.unchanged f.body x.path) (chain : Own.Source.Forward x.path b) :
    possible f choices b ∧ active f.after b ∧ ¬b.release f.after := by
  obtain ⟨desc,ep,off,proj⟩ := flatten chain
  obtain ⟨valid,_⟩ := Call.retain run fresh ok kept
  rw [show active f.after b = active k.1 b by rw [out],out]
  obtain ⟨_,_,cur,no,_,present⟩ := Own.Source.forwarding chain k.1
  exact ⟨⟨x,input,source,desc,ep.symm,off,_,_,proj⟩,⟨cur.mpr valid.1,present valid.2⟩,no⟩

-- Reconstruct the contract's view promise, including all other
-- candidate origins named by its declaration, on this activation.
theorem view_promise {m : Machine} {locate : Resolve m} {q k : Config m}
    {f : Agreement.Frame} {summary : Standard.Contracts.Summary}
    {promise : Standard.Contracts.Promise} {choices x b}
    (run : Segment locate q f.body k) (fresh : Fresh q.1) (out : f.after = k.1)
    (decl : promise.origin = .view choices) (input : x ∈ f.inputs)
    (source : x.component ∈ choices) (ok : active q.1 x.path)
    (kept : Call.unchanged f.body x.path) (chain : Own.Source.Forward x.path b)
    (safe : ∀ d ∈ summary.demands, d.input ∈ choices → ∀ y ∈ f.inputs,
      y.component = d.input → Call.durationOK y.path b (d.clause.kind == .exclusive) f.later) :
    promised summary f promise b := by
  obtain ⟨alias,cur,_⟩ := returned run fresh out input source ok kept chain
  refine ⟨cur.1,cur.2,?_⟩
  rw [decl]
  exact ⟨alias,fun d mem possible y haveY eq =>
    (Call.duration_exact.mp (safe d mem possible y haveY eq)).2⟩

-- Allow a different source per branch. Each returned view must remain
-- tied to a retained origin at use. Missing branches are a separate
-- coverage obligation on the caller.
theorem joined {es : List Branch} {key} (split) (hit : ∃ e ∈ es, e.key = key)
    (returnedBy : ∀ e ∈ es, e.key = key → ∃ src, active e.state.heap src ∧
      Own.Source.Forward src e.state.access) :
    permitsBranch es key split ∧
    ∀ e ∈ es, e.key = key → ¬e.state.access.release e.state.heap := by
  refine ⟨⟨hit,all_current split ?_⟩,?_⟩
  · intro e mem yes
    obtain ⟨_,a,path⟩ := returnedBy e mem yes
    obtain ⟨_,_,cur,_,_,fits⟩ := Own.Source.forwarding path e.state.heap
    exact ⟨cur.mpr a.1,fits a.2⟩
  intro e mem yes
  obtain ⟨_,_,path⟩ := returnedBy e mem yes
  exact (Own.Source.forwarding path e.state.heap).2.2.2.1

theorem permission {m : Machine} {locate : Resolve m} {q k : Config m} {xs a}
    (run : Segment locate q xs k) (fresh : Fresh q.1) (valid : active q.1 a)
    (head body : Option Site) {i n : Nat} (fits : i+n ≤ a.allocation.size) :
    a.write (Standard.General.Authority.slice head body) k.1 i n ↔
      preserved a.allocation.base xs ∧
      (if Projection.backing ∈ a.path then body else head) = none ∧ a.allocation.mutable :=
  Trace.destination run fresh valid _ fits

theorem readonly {a : AccessPath} (locked : a.allocation.mutable = false) (h perm i n) :
    ¬a.write perm h i n ∧ ¬a.release h ∧ ¬Vetting.legal h (.transfer a.allocation) :=
  ⟨fun yes => Bool.noConfusion (locked.symm.trans yes.2.2.1),
   fun yes => Bool.noConfusion (locked.symm.trans yes.2.1.2.1),
   fun yes => Bool.noConfusion (locked.symm.trans yes.1.2.1)⟩

end Practical.Storage.Views
