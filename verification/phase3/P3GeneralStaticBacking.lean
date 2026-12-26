import P3GeneralTyped

/- Constant backing is private to a program execution. An image frame
   outlives every ordinary activation, unlike a lexical local. -/
namespace Production.Standard.General.Control
open PartC
set_option autoImplicit false

variable {α : Type} (k : Callee) (v : Value) (w : Window)
  (fs : List (Frame α)) (t : Table α) (encode : List α → List Value)
  (use : Window → Term α) (n c : Nat)

theorem imageLocked :
    (imageView w).base = w.base ∧ (imageView w).size = w.size ∧
    (imageView w).mutable = false ∧ (imageView w).owner = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem noStaticOwner (s : Shared) : ¬(imageView w).owns s :=
  fun h => Bool.false_ne_true h.2.1

theorem nilRelease (p : Site) (write : Bool) :
    Resolved.Core.primitive p .release [.data (.view ⟨⟨0,0,0⟩,0,write,none⟩)] = skip := rfl

theorem realEmpty (p : Site) (r : Ref) (write : Bool) (live : 0 < r.generation) :
    Resolved.Core.primitive p .release [.data (.view ⟨r,0,write,none⟩)] =
    .action (.release p ⟨r,0,write,none⟩ skip) := by
  have different : r ≠ ⟨0,0,0⟩ := by
    intro same
    rw [same] at live
    exact (Nat.lt_irrefl _) live
  change (if r = ⟨0,0,0⟩ ∧ (0 : Nat) = 0 ∧ (none : Option Nat) = none
    then skip else .action (.release p ⟨r,0,write,none⟩ skip)) = _
  exact ite_eq_right (fun h => different h.1)

theorem imageAppend (gs : List (Frame α)) :
    imageAt k (fs ++ gs) = (imageAt k fs <|> imageAt k gs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp only [List.cons_append,imageAt,ih]
    split <;> rfl

theorem imageAdded (absent : imageAt k fs = none) :
    imageAt k (fs ++ [.image k v w]) = some (v,w) := by
  rw [imageAppend,absent]
  simp [imageAt]

theorem imageSeparate (other : Callee) (different : other ≠ k) :
    imageAt k (fs ++ [.image other v w]) = imageAt k fs := by
  rw [imageAppend]
  cases imageAt k fs <;> simp [imageAt,different]

theorem imageFirst (absent : imageAt k fs = none) :
    step t encode ⟨.readOnly k v use,fs,n⟩ c =
    .allocate k.1 n 0 v (fun owner =>
      ⟨use (imageView owner),fs ++ [.image k v owner],n+1⟩) := by
  simp only [step,absent]

theorem imageAgain (present : imageAt k fs = some (v,w)) :
    step t encode ⟨.readOnly k v use,fs,n⟩ c =
    .advance none none ⟨use (imageView w),fs,n⟩ := by
  simp [step,present]

theorem imageChanged (present : imageAt k fs = some (v,w))
    (new : Value) (different : v ≠ new) :
    step t encode ⟨.readOnly k new use,fs,n⟩ c =
    .stop (.failed "inconsistent constant data") := by
  simp [step,present,different]

theorem imageExit (r : Exit α) :
    resume encode r (.image k v w :: fs) n =
    .release k.1 w ⟨.finish r,fs,n⟩ := rfl

end Production.Standard.General.Control
