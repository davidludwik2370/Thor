import P3GeneralRowBindingCommit

/- A prefix denotes the observations available through every subview,
   including the complete provenance of every pointer in that subview.
   These facts are independent of element width, alignment and kind. -/
namespace Production.Standard.General.Space
open PartC
set_option autoImplicit false

def Preserved (old new : Value) (length : Nat) : Prop :=
  ∀ width off size name, off + size ≤ length →
    bytesAt width new off size name = bytesAt width old off size name

theorem refl (v : Value) (n) : Preserved v v n := fun _ _ _ _ _ => rfl

theorem chain {a b c n m} (left : Preserved a b n) (right : Preserved b c m) (le : m ≤ n) :
    Preserved a c m := fun w i l t ok => (right w i l t ok).trans (left w i l t (Nat.le_trans ok le))

def extend (v : Value) (bytes : Nat) : Value :=
  {v with bits := v.bits ++ List.replicate (bytes - v.bits.length) 0}

theorem extent {v : Value} {bytes} (bound : v.bits.length ≤ bytes) :
    (extend v bytes).bits.length = bytes := by
  simp [extend]
  omega

private theorem headBits {α : Type} {xs : List α} {off size : Nat} (ys : List α)
    (bound : off + size ≤ xs.length) :
    ((xs ++ ys).drop off).take size = (xs.drop off).take size := by
  rw [List.drop_append_of_le_length (by omega)]
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem grown (v : Value) (bytes) : Preserved v (extend v bytes) v.bits.length := by
  intro w i n tag valid
  unfold bytesAt
  simp only [extend,List.length_append,List.length_replicate,headBits _ valid]
  congr 1
  congr 1
  funext x
  rcases x with ⟨a,r⟩
  dsimp only
  split <;> split <;> first | rfl | omega

theorem before {v : Value} {i : Nat} (width : Nat) (src : Value)
    (fits : i + src.bits.length ≤ v.bits.length) :
    ∀ off size name, off + size ≤ i →
      bytesAt width (Production.overwrite width v i src) off size name =
        bytesAt width v off size name := by
  intro off size name valid
  have pre : (((Production.overwrite width v i src).bits.drop off).take size) =
      (v.bits.drop off).take size := by
    simp only [Production.overwrite,List.append_assoc]
    rw [headBits _ (by rw [List.length_take]; omega)]
    conv => rhs; rw [← List.take_append_drop i v.bits]
    rw [headBits _ (by rw [List.length_take]; omega)]
  unfold bytesAt
  rw [pre,overwriteSize width v src i fits]
  congr 1
  simp only [Production.overwrite,List.filterMap_append]
  have extra : ∀ rs : List (Nat × Ref),
      (rs.filterMap fun (j,r) =>
         if 0 < width ∧ j + width ≤ src.bits.length then some (i+j,r) else none).filterMap
        (fun (j,r) => if 0 < width ∧ off ≤ j ∧ j + width ≤ off + size ∧ j + width ≤ v.bits.length
          then some (j-off,r) else none) = [] := by
    intro rs
    rw [List.filterMap_filterMap,List.filterMap_eq_nil_iff]
    rintro ⟨j,r⟩ _
    dsimp only
    split
    · change (if 0 < width ∧ off ≤ i+j ∧ i+j+width ≤ off+size ∧ i+j+width ≤ v.bits.length
        then some (i+j-off,r) else none) = none
      split <;> first | rfl | omega
    · rfl
  rw [extra,List.append_nil,List.filterMap_filter]
  congr 1
  funext x
  rcases x with ⟨j,r⟩
  dsimp only
  split
  · rfl
  · rename_i discarded
    simp only [decide_eq_true_eq] at discarded
    split
    · rename_i hit
      exact (discarded (.inr (.inl (Nat.le_trans hit.2.2.1 valid)))).elim
    · rfl

end Production.Standard.General.Space
