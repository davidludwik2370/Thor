import P3GeneralTypes
import P3Owners

/- Path-specific authority for inline storage and slice views. This
   describes well-typed paths only. The heap decides liveness separately.
   Raw pointer and foreign authority do not follow from a slice view. -/
namespace Production.Standard.General
open PartC
set_option autoImplicit false

inductive Projection where
  | field (member : Site)
  | item (index : Nat)
  | backing
  deriving DecidableEq

abbrev Route := List Projection

-- A reason carries the declaration that blocks the attempted write.
-- A projection into a value restricts the domain to its descendants.
abbrev Authority := Route → Option Site

namespace Authority
def below (a : Authority) (xs : Route) : Authority := fun ys => a (xs ++ ys)

theorem descend (a : Authority) (xs ys : Route) :
    (a.below xs).below ys = a.below (xs ++ ys) := by
  funext zs
  simp [below]

-- A fresh inline copy can be overwritten, including any embedded header.
-- Once a path crosses a borrowed backing edge, the referent remains shared.
def copy (a : Authority) : Authority :=
  fun route => if .backing ∈ route then a route else none

theorem inline (a : Authority) {xs : Route} (h : .backing ∉ xs) :
    a.copy xs = none := by simp [copy,h]

theorem shared (a : Authority) (xs ys : Route) :
    (a.copy).below (xs ++ [.backing]) ys = a.below (xs ++ [.backing]) ys := by
  simp [copy,below]

theorem repeated (a : Authority) : a.copy.copy = a.copy := by
  funext xs
  by_cases h : Projection.backing ∈ xs <;> simp [copy,h]

-- Replacing a writable subobject replaces the permissions belonging to
-- the old value. Reject a write through a protected path. The layout
-- rule separately requires an actual subobject of the assigned type.
def replace (a : Authority) (xs : Route) (v : Authority) : Option Authority :=
  if (a xs).isSome then none else
    some (fun ys => if xs <+: ys then v.copy (ys.drop xs.length) else a ys)

theorem replacement (a v : Authority) (xs : Route) (ok : a xs = none) :
    ∃ next, a.replace xs v = some next ∧ next.below xs = v.copy ∧
      ∀ ys, ¬ xs <+: ys → next ys = a ys := by
  unfold replace
  rw [ok]
  refine ⟨_,rfl,?_,?_⟩
  · funext ys
    simp [below]
  · intro ys other
    simp [other]

theorem protectedWrite (a v : Authority) (xs : Route) (p : Site) (h : a xs = some p) :
    a.replace xs v = none := by simp [replace,h]

-- Header rebinding and mutations reached through that header are
-- separate. Use the declaration site, never the visible spelling.
def slice (header elements : Option Site) : Authority :=
  fun xs => if .backing ∈ xs then elements else header

open Calls
theorem formal (h : Header) (p : Site) :
    Owners.parameterSlot h p = true ↔ ∃ b ∈ h.params, b.2.atName = p := by
  simp [Owners.parameterSlot]

theorem guarded (c : Check) (p : Site) :
    (Owners.protectedAt c p).isSome = true ↔
    ∃ b ∈ c.locals, b.2.atName = p ∧ b.2.ty = .slice ∧ b.2.fixed = true ∧
      ((∀ f ∈ c.here.params, f.2.atName ≠ p) ∨ b.2.permission = .readOnly) := by
  have exactGuard : (Owners.protectedAt c p).isSome = Owners.guarded c p := by
    unfold Owners.protectedAt
    split <;> simp_all
  rw [exactGuard]
  simp [Owners.guarded,Owners.parameterSlot,and_assoc]

-- Authority needs one denial site. Consult the source end of the
-- diagnostic chain and retain protection even for an empty chain.
def originSite (c : Check) (p : Site) : Option Site :=
  (Owners.protectedAt c p).map fun sites => sites.head?.getD p

def localSlice (c : Check) (b : Calls.Binding) : Authority :=
  slice (if b.fixed then some b.atName else none) (originSite c b.atName)

theorem header (c : Check) (b : Calls.Binding) (fixed : b.fixed = true) :
    localSlice c b [] = some b.atName ∧
    ∀ tail, localSlice c b (.backing :: tail) = originSite c b.atName := by
  simp [localSlice,slice,fixed]

theorem inner (c : Check) (b : String × Calls.Binding) (visible : b ∈ c.locals)
    (ty : b.2.ty = .slice) (fixed : b.2.fixed = true)
    (different : ∀ f ∈ c.here.params, f.2.atName ≠ b.2.atName) (xs : Route) :
    ((localSlice c b.2).copy (.backing :: xs)).isSome = true := by
  have origin := (guarded c b.2.atName).mpr ⟨b,visible,rfl,ty,fixed,.inl different⟩
  simpa [localSlice,slice,copy,originSite] using origin

variable {α : Type} {t : Representation α}

-- Capturing a destination can narrow physical authority but never
-- revive a dead allocation or grant write access to a protected region.
def restrict (a : Authority) (xs : Route) (v : Cell t) : Cell t :=
  ⟨{v.region with mutable := (a xs).isNone && v.region.mutable},v.size⟩

theorem usable (a : Authority) (xs : Route) (v : Cell t) (h : Heap) :
    Vetting.legal h (.write (a.restrict xs v).region 0 t.width) ↔
    a xs = none ∧ Vetting.legal h (.write v.region 0 t.width) := by
  rw [Cell.writableExactly,Cell.writableExactly]
  simp [restrict,and_assoc,Window.present]

end Authority
end Production.Standard.General
