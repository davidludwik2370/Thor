import PickOrder
import P3GeneralSpecOutcomes

namespace Practical.Pick
open Production.Standard.General Spec Spec.Calculus Source.Sequence.Fold Application
set_option autoImplicit false
variable {a : Selection.Input} {xs : List Callable.Header}

theorem unsatisfied (full : Selection.complete a xs)
    (bad : ∀ m ∈ Selection.alternatives a.target, ∀ p, Selection.applicable a m p →
      Selection.condition a p = some false) : Selection.rejects a := by
  have empty : xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro h has
    obtain ⟨m,seen,p,ok,_,sat⟩ := (live full).mp has
    rw [bad m seen p ok] at sat
    contradiction
  exact ⟨xs,full,by simp [empty,Selection.best]⟩

theorem tie {h k} (full : Selection.complete a xs)
    (best : h ∈ Selection.best a xs) (also : k ∈ xs) (distinct : h.key ≠ k.key)
    (equal : let top := (xs.map fun d => (a.group.native d.key).features).foldl max 0
             Ranking.score a.group top h.key = Ranking.score a.group top k.key) :
    Selection.rejects a := by
  refine ⟨_,full,fun len => ?_⟩
  obtain ⟨x,one⟩ := List.length_eq_one_iff.mp len
  rw [one,List.mem_singleton] at best
  subst x
  have pick : Selection.selects a h := ⟨xs,full,one⟩
  exact distinct (congrArg Linking.Head.key (((priority pick full).2 k also).2 equal))

theorem unresolved {m p} (seen : m ∈ Selection.alternatives a.target)
    (applies : Selection.applicable a m p) (gap : Selection.condition a p = none) :
    ¬Selection.rejects a ∧ ∀ h, ¬Selection.selects a h := by
  have impossible : ∀ live, ¬Selection.complete a live := by
    intro live full
    obtain ⟨_,someValue,_⟩ := full.2.2.1 m seen p applies
    rw [gap] at someValue
    contradiction
  exact ⟨fun ⟨_,ok,_⟩ => impossible _ ok,fun _ ⟨_,ok,_⟩ => impossible _ ok⟩

theorem at_use {a : Phases.Call} (bad : Selection.rejects a.selection)
    (env choices) :
    (Phases.decision env a choices (.reject ⟨"check","fn-specialize",a.atUse,[]⟩)) ∧
    (∀ h, ¬Selection.selects a.selection h) ∧
    (∀ b w (t : Forms.Tag Form) p gs xs, (t.syntaxData = .application (.query a) ∨
      application t.syntaxData = some a) → a.atUse = t.atUse.atSource →
      Conflict b w t p gs xs (demandError t.atUse "fn-specialize")) := by
  refine ⟨.inl ⟨bad,rfl⟩,?_,fun _ _ _ _ _ _ used site => .overload used site bad⟩
  intro h selected
  obtain ⟨_,full,fail⟩ := bad
  exact fail (by simp [unique selected full])

end Practical.Pick
