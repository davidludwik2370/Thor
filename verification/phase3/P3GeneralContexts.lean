import P3GeneralJudgment

namespace Production.Standard.General.Source
open PartC
set_option autoImplicit false
variable {α : Type}

-- A different entry point, argument list, initial state or public
-- invocation may select a different elaborated source body. Absence
-- is allowed exactly outside the domain of the declared interface.
abbrev Entries (α : Type) := Context → Option (Node α)

structure Prepared (s : Rules α) (admitEntry : Context → Prop) (b : Entries α) : Prop where
  exactDomain : ∀ c, admitEntry c ↔ (b c).isSome
  all : ∀ c tree, b c = some tree → ∃ ts, Ready s tree ts

def evaluateAll (p : Control.Project α) (b : Entries α) :=
  {p with entry := fun c => (b c).map evaluate}

def selectAll (p : Control.Project α) (s : Rules α) (b : Entries α) :=
  {p with entry := fun c => (b c).bind (expected s.compatible s.odin s.thor)}

theorem agreeAll {s domain b} (h : Prepared s domain b) (p : Control.Project α) :
    selectAll p s b = evaluateAll p b := by
  have entries : (fun c => (b c).bind (expected s.compatible s.odin s.thor)) =
      fun c => (b c).map evaluate := by
    funext c
    cases eq : b c with
    | none => rfl
    | some tree =>
      obtain ⟨_,ready⟩ := h.all _ _ eq
      exact composed ready.1
  simp only [selectAll,evaluateAll,entries]

theorem total {s domain b} (h : Prepared s domain b) (p : Control.Project α) (c) :
    (selectAll p s b).entry c = none ↔ ¬domain c := by
  rw [agreeAll h,h.exactDomain]
  simp [evaluateAll]

theorem commands {s domain b} (h : Prepared s domain b)
    (p : Control.Project α) (api : Public) (req : Context → Observation → Prop)
    (w : ThorShipReads.World) (effects : List Effect) :
    Flow.resolve w effects ((selectAll p s b).plan api req) =
      some (.valid (Flow.behavior (evaluateAll p b).machine api req effects)) ∧
    (Flow.behavior (evaluateAll p b).machine api req effects).memory =
      Flow.memory (selectAll p s b).machine := by
  rw [agreeAll h]
  exact Control.Project.delivery _ _ _ _ _

-- A resolved formal accepts exactly one value per syntactic child.
-- A spreading context may instead choose to flatten packs explicitly.
def separate (inputs outputs : List Ground) (groups : List (List Ground)) (out : List Ground) :=
  groups = inputs.map (fun t => [t]) ∧ out = outputs
def splice (inputs outputs : List Ground) (groups : List (List Ground)) (out : List Ground) :=
  groups.flatten = inputs ∧ out = outputs

theorem packs (a b : Ground) (out : List Ground) :
    separate [a,b] out [[a],[b]] out ∧ ¬separate [a,b] out [[a,b]] out ∧
    splice [a,b] out [[a,b]] out := by
  exact ⟨⟨rfl,rfl⟩,fun bad => (by decide : (1:Nat) ≠ 2) (congrArg List.length bad.1),⟨rfl,rfl⟩⟩

theorem differentRules (f g : Fragment α) (a b out)
    (left : f.signature = separate [a,b] out)
    (right : g.signature = splice [a,b] out) : ¬identical f g := by
  intro bad
  have both := bad.1 [[a,b]] out
  rw [left,right] at both
  exact (packs a b out).2.1 (both.mpr (packs a b out).2.2)

end Production.Standard.General.Source
