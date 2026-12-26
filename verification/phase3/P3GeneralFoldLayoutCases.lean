import P3GeneralFoldLayout

namespace Production.Standard.General.Source.Sequence.Fold.LayoutTests
open PartC (Callee)
set_option autoImplicit false
set_option maxRecDepth 5000

theorem scalarFamilies :
    atom "complex64" = some .fixed ∧ atom "quaternion256" = some .fixed ∧
    atom "i32le" = some .fixed ∧ atom "u128be" = some .fixed ∧
    atom "f16be" = some .fixed ∧ atom "string16" = some .localOnly ∧
    atom "intle" = none ∧ atom "complex64be" = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def layers : Nat → Ground
  | 0 => .native "int"
  | n + 1 => .fixed 1 (layers n)

theorem distance (types : Layouts) (m n : Nat) :
    LayoutPath types (layers m) n ↔ n ≤ m := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨fun _ => Nat.le_refl _,fun _ => .root⟩
    | succ n =>
      rw [layers]
      exact ⟨fun h => (by cases h),fun h => by omega⟩
  | succ m ih =>
    cases n with
    | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => .root⟩
    | succ n =>
      rw [layers]
      constructor
      · intro h
        cases h with
        | array sub => exact Nat.succ_le_succ ((ih n).mp sub)
      · intro h
        exact .array ((ih n).mpr (Nat.le_of_succ_le_succ h))

theorem limit (types : Layouts) (side : Boundary) :
    Transfer types side (layers 24) .fixed ∧
    Transfer types side (layers 25) .localOnly ∧
    ¬Transfer types side (layers 25) .fixed := by
  have fixed (n : Nat) : Shape types side (layers n) .fixed := by
    induction n with
    | zero => exact .scalar rfl
    | succ n ih => exact .array ih
  have past := (distance types 25 25).mpr (Nat.le_refl _)
  exact ⟨.inr ⟨fun h => (by decide : ¬25 ≤ 24) ((distance types 24 25).mp h),fixed _⟩,
    .inl ⟨past,rfl⟩,fun h => by cases depthLimit past h⟩

theorem recursive (types : Layouts) (k : Callee) (side : Boundary)
    (layout : types k = some (.aggregate "struct" [("kids",.slice (.declared k))])) :
    Transfer types side (.declared k) .localOnly ∧
    ∀ s, Transfer types side (.declared k) s → s = .localOnly := by
  have long (n : Nat) : LayoutPath types (.declared k) (2*n + 1) := by
    induction n with
    | zero => exact .named layout (.field (by simp) (List.mem_singleton_self _) .root)
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2*n + 1 + 1 + 1 by omega]
      exact .named layout (.field (by simp) (List.mem_singleton_self _) (.slice ih))
  exact ⟨.inl ⟨long 12,rfl⟩,fun _ => depthLimit (long 12)⟩

theorem missing (types : Layouts) (k : Callee) (no : types k = none)
    (side : Boundary) (s : Storage) : ¬Transfer types side (.declared k) s := by
  rintro (⟨p,_⟩ | ⟨_,h⟩)
  · cases p with | named someLayout _ => simp [no] at someLayout
  · cases h with | named someLayout _ => simp [no] at someLayout

theorem inline (types : Layouts) :
    Shape types .result (bounded 4 (.native "int")) .fixed ∧
    Shape types .result (bounded 4 (.slice (.native "int"))) .backing ∧
    Shape types .input (bounded 4 (.native "int")) .localOnly ∧
    Shape types .result (.dynamic (.native "int")) .backing :=
  ⟨.boundedArray (s := .fixed) (.scalar rfl),
    .boundedArray (s := .backing) (.slice (s := .fixed) (.scalar rfl)),
    .boundedArray (s := .fixed) (.scalar rfl),.dynamic (s := .fixed) (.scalar rfl)⟩

end Production.Standard.General.Source.Sequence.Fold.LayoutTests
