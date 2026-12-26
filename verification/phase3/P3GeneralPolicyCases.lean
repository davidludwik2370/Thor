import P3GeneralPolicy
import P3GeneralExitCases

namespace Production.Standard.General.Policy.Cases
open PartC Attributes Control.Cases
set_option autoImplicit false

def effects (act : Action) : Effects := fun k =>
  if k = key 0 then [⟨site 3,.target (key 1)⟩]
  else [⟨site 5,.target (key 0)⟩,⟨site 9,act⟩]

theorem fatal : noAllocation (effects .reporting) (key 0) := by
  apply closed (inv := fun _ => True) _ trivial
  intro k _ op mem
  simp only [effects] at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    trivial
  · rcases List.mem_cons.mp mem with rfl|tail
    · trivial
    · obtain rfl := List.mem_singleton.mp tail
      trivial

theorem indirect (a : Action) (bad : a = .allocate ∨ a = .mayAllocate ∨ a = .unresolved) :
    Charge (effects a) (key 0) [site 3,site 9] ∧ ¬noAllocation (effects a) (key 0) := by
  have first : (⟨site 3,.target (key 1)⟩ : Operation) ∈ effects a (key 0) := by
    simp [effects]
  have last : (⟨site 9,a⟩ : Operation) ∈ effects a (key 1) := by
    simp [effects,key,site]
  have path := Charge.call first rfl (Charge.direct last bad)
  exact ⟨path,fun ok => ok _ path⟩

def policies : Policies :=
  [(site 1,{ unused := some (site 5), ignored := [.pure,.unused,.lifetimeUnknown] })]
def issue := forbidden policies ⟨site 1,site 2,.typeQuery⟩

theorem notices :
    issue.isSome ∧ (forbidden policies ⟨site 1,site 2,.address⟩).isSome ∧
    (forbidden policies ⟨site 1,site 2,.attribute⟩).isNone ∧
    (forbidden policies ⟨site 3,site 2,.read⟩).isNone ∧
    quiet policies (.recommendation (site 1) .pure) ∧
    quiet policies (.uncertain [site 1] false) ∧
    ¬quiet policies (.uncertain [site 1,site 2] false) ∧
    ¬quiet policies (.uncertain [site 1] true) ∧
    ¬quiet policies (.confirmed (site 1)) ∧
    ¬quiet policies (.mandatory ⟨"check","attr-unused",site 2,[site 1]⟩) := by decide +kernel

def remake (p : Site) : String → Option (Nat × List Diagnostic.Segment) :=
  fun _ => some (10,[⟨0,10,p,false⟩])

theorem lineage :
    remap ("generated.odin",3,4) [remake ("helper.thor",1,7),remake (site 30)] = some (site 30) ∧
    remap ("generated.odin",11,12) [remake (site 30)] = none := by decide +kernel

-- The leading non-BMP code point uses four bytes and two UTF-16 units.
theorem columns :
    units true ['😀','x'] = 3 ∧ units false ['😀','x'] = 5 ∧
    units true ['界'] = 1 ∧ units false ['界'] = 3 := by decide +kernel

end Production.Standard.General.Policy.Cases
