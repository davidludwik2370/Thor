import P3GeneralPackage
import P3GeneralOverlapCases

namespace Production.Standard.General.Source.Package.Tests
open PartC Control Control.Cases Production.Standard.General.Source.Cases
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

def decl : Definition W :=
  ⟨⟨key 2,false,"odin",[],[⟨num,none⟩]⟩,fun _ _ _ => body⟩
def install (d : Definition W) : Declarations W :=
  fun k => if k = key 2 then some d else none
def call : Activation W := ⟨key 2,site 8,[],17⟩
def good : Dictionary W := fun _ => rules (some (leaf 5))

theorem installed : Covered (install decl) good := by
  constructor
  · intro k d h
    unfold install at h
    split at h
    · rename_i eq
      cases h
      exact eq.symm
    · contradiction
  · intro a d tree h m
    unfold install at h
    split at h
    · cases h
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp m
      exact accepted
    · contradiction

theorem execute : ∃ f, byRule installed (key 2) = some f ∧
    (∀ n, ok (f (site 8) [] n) [4] (.returned [Pilot.encode 4])) ∧
    f (site 8) [5] 99 = .action (.stop (.failed "unmatched argument count")) := by
  rw [sameTable]
  exact ⟨Linking.Definition.activate ⟨decl.head,fun _ _ _ => evaluate body⟩,
    rfl,fun _ => sameSpelling.2.2.2,rfl⟩

theorem absent : ¬Covered (install decl) (fun _ => rules none) :=
  Package.missing (a := call) (d := decl) rfl rfl cold rfl

theorem wrongKey : ¬Covered (install {decl with head := {decl.head with key := key 3}}) good := by
  intro h
  have wrong : key 3 = key 2 := h.key (key 2) {decl with head := {decl.head with key := key 3}} rfl
  exact (by decide +kernel : key 3 ≠ key 2) wrong

def noOutputs : Definition W := {decl with head := {decl.head with outputs := []}}

theorem wrongPack : ¬Covered (install noOutputs) good := by
  intro h
  have typed : Typed body [] := (h.bodies call noOutputs body rfl rfl).2
  cases typed with
  | formed _ fits =>
    have impossible : ([] : List Ground) = [num] := fits.2
    contradiction

end Production.Standard.General.Source.Package.Tests
