import P3GeneralSpecialization
import P3GeneralSpecDefaults
import P3GeneralSourceOrdered

namespace Practical.Generic
open PartC (Callee Site Value)
open Production.Standard.General Spec Spec.Defaults Source.Sequence.Fold
set_option autoImplicit false

theorem evidence {n port hole ty} (ok : inferred n port hole = some ty) :
    hole.paths ≠ [] ∧ ∀ a ∈ hole.paths, project n port a = some ty := by
  unfold Defaults.inferred at ok
  split at ok
  · rename_i first rest shape
    simp [Option.bind_eq_some_iff,guard] at ok
    simpa [shape] using ok
  · contradiction

theorem mapped {A B : Type} {f : A → Option B} {xs ys}
    (ok : List.mapM f xs = some ys) {x} (mem : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨head,h,tail,t,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨y,seen,eq⟩ := ih t later
    exact ⟨y,List.mem_cons_of_mem _ seen,eq⟩

def earlier (lit : Defaults.Literal) := (lit.inputs.filterMap fun
  | .earlier _ name => some name
  | _ => none).eraseDups

def independent (lit : Defaults.Literal) := (lit.inputs.filterMap fun
  | .independent p => some p
  | _ => none).eraseDups

theorem instance_key {n tags parent port lit holes k}
    (ok : Defaults.key n tags parent port lit holes = some k) :
    k.1 = lit.site ∧ (k.2.map Prod.fst).Nodup ∧ holes.map Hole.binder = independent lit ∧
    (∀ name ∈ earlier lit, ∃ v, parent.2.lookup name = some v ∧ (name,v) ∈ k.2) ∧
    (∀ h i, (h,i) ∈ holes.zipIdx → ∃ ty, ("$inline/" ++ toString i,tags.token ty) ∈ k.2 ∧
      h.paths ≠ [] ∧ ∀ a ∈ h.paths, project n port a = some ty) := by
  simp [Defaults.key,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,binders,prior,havePrior,fresh,haveFresh,nd,rfl⟩ := ok
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simpa using nd
  · exact binders
  · intro name seen
    obtain ⟨pair,mem,get⟩ := mapped havePrior seen
    simp [Option.bind_eq_some_iff] at get
    obtain ⟨v,lookup,rfl⟩ := get
    exact ⟨v,lookup,List.mem_append_left _ mem⟩
  · intro h i atSlot
    obtain ⟨pair,mem,get⟩ := mapped haveFresh atSlot
    simp [Option.bind_eq_some_iff] at get
    obtain ⟨ty,lookup,rfl⟩ := get
    exact ⟨ty,List.mem_append_right _ mem,evidence lookup⟩

open Source.Raw.Types

-- The dependent fallback is read at the declaration prefix, including
-- the actual callback interface. An override has no fallback read.
theorem omitted {reader bs expr h value notes ty}
    (cb : queryHead reader bs expr = some (some h))
    (outputs : h.head.outputs ≠ [])
    (names : ((Application.fields h.head.outputs).map Prod.fst).Nodup)
    (decl : reader.read bs expr = some (value,notes)) (typed : value.ground = some ty) :
    dependentChoice reader bs expr none = some (some (value,notes)) := by
  simp [dependentChoice,cb,outputs,names,decl,chooseType,typed,guard]

theorem supplied {reader bs expr h arg value ty}
    (cb : queryHead reader bs expr = some (some h))
    (outputs : h.head.outputs ≠ [])
    (raw : chooseType (some arg) (fun _ => none) = some value)
    (typed : value.ground = some ty) (fits : compatibleResult reader.lookup h.head.outputs ty = some true) :
    dependentChoice reader bs expr (some arg) = some (some (value,[])) := by
  simp [dependentChoice,cb,outputs,raw,typed,fits]

theorem incompatible {reader bs expr h arg value ty}
    (cb : queryHead reader bs expr = some (some h))
    (outputs : h.head.outputs ≠ [])
    (raw : chooseType (some arg) (fun _ => none) = some value)
    (typed : value.ground = some ty) (no : compatibleResult reader.lookup h.head.outputs ty = some false) :
    dependentChoice reader bs expr (some arg) = some none := by
  simp [dependentChoice,cb,outputs,raw,typed,no]

theorem specialized {h : Reference.Surface.Header} {key selected t entry children stage}
    (ok : Reference.Surface.instanceBody t entry h key stage = some (selected,children)) :
    selected.head.key.1 = h.head.key.1 ∧
    selected.head.key.2 = key.2 ∧ selected.head.key.2.map Prod.fst = h.staged ∧
    ∀ f ∈ selected.head.inputs, f.name ∉ h.staged := by
  obtain ⟨eq,site,rest⟩ := Reference.Surface.instantiatedAt ok
  exact ⟨site,congrArg Prod.snd eq,rest⟩

end Practical.Generic
