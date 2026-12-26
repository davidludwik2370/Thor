import P3GeneralWiring
import P3GeneralPackageCases

namespace Production.Standard.General.Source.Wiring.Tests
open Control.Cases Source.Cases
set_option autoImplicit false

def scalar : Pack := [(num,.value)]
def input (n : Nat) := Form.atUse (literal n) [] scalar []
def selection := Form.atUse form [scalar,scalar] scalar [input 4,input 5]
def chosen := rules (some (leaf 5))

-- Both children occupy the same source span under distinct instantiations.
-- Only the selected one contributes an effect, but both must type-check.
theorem connects : Connects chosen selection body := by
  apply Connects.node [(input 4, .apply (literal 4) (leaf 4) []),
    (input 5, .apply (literal 5) (leaf 5) [])]
  · exact ⟨rfl,decision,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
  · rfl
  · exact ⟨rfl,rfl⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl|next
  · exact .node [] ⟨rfl,leaf 4,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩ rfl ⟨rfl,rfl⟩ (by simp)
  · obtain rfl := List.mem_singleton.mp next
    exact .node [] ⟨rfl,leaf 5,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩ rfl ⟨rfl,rfl⟩ (by simp)

theorem sameOutcome : assemble chosen (sites selection) = some (evaluate body) :=
  behavior connects

theorem reordered :
    Ready chosen body [num] ∧
    ¬Connects chosen (.atUse form [scalar,scalar] scalar [input 5,input 4]) body := by
  refine ⟨accepted,fun ok => ?_⟩
  have h := (original connects).symm.trans (original ok)
  simp only [selection,sites,input,List.map_cons,List.map_nil,Syntax.node.injEq,
    List.cons.injEq] at h
  exact (by decide : literal 4 ≠ literal 5) h.2.1.1

-- Static addressability and writability are independent. Neither an
-- ordinary value nor an addressless destination can supply &x.
theorem wrongPlace (any : Rules W) (term : Node W) (site child : Occurrence) (r : Role)
    (wrong : r ≠ .place true true) :
    ¬Connects any (.atUse site [[(num,.place true true)]] []
      [.atUse child [] [(num,r)] []]) term := by
  intro ok
  have mismatch := matched ok
  simp [output,Ne.symm wrong] at mismatch

open Package.Tests

theorem shared : Bodies (install decl) good
    (fun k => if k = key 2 then some selection else none) := by
  constructor
  · intro k
    simp only [install]
    split <;> rfl
  · intro k d p h found
    unfold install at h
    split at h
    · rename_i same
      subst k
      rw [ite_eq_left rfl] at found
      cases found
      cases h
      exact ⟨rfl,rfl⟩
    · contradiction
  · intro a d p tree h found held
    unfold install at h
    split at h
    · rename_i same
      rw [ite_eq_left same] at found
      cases found
      cases h
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp held
      exact connects
    · contradiction

-- Same type and returned number. The later call silently replaces a
-- conditional by its first arm. Runtime serials cannot alter the source.
theorem changed (forms) :
    let changed : Package.Definition W :=
      {decl with source := fun _ _ n => if n = 0 then body else .apply (literal 4) (leaf 4) []}
    ¬Bodies (install changed) good forms := by
  intro changed h
  have same := stable h (a := {call with serial := 0}) (b := call) (d := changed)
    (x := body) (y := .apply (literal 4) (leaf 4) []) rfl rfl rfl rfl
  simp only [body,observed,Syntax.node.injEq,List.map_cons,List.map_nil] at same
  contradiction

end Production.Standard.General.Source.Wiring.Tests
