import VetSource
namespace VetStorage
open VetAccess

-- Width is a property of the destination. Values are mathematical naturals
-- until an operation explicitly narrows them to their machine representation.
def narrow (bits x : Nat) := x % 2^bits

theorem fits_width (bits x : Nat) : narrow bits x < 2^bits :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem lossless (bits x : Nat) : narrow bits x = x ↔ x < 2^bits := by
  constructor
  · intro h
    exact h ▸ fits_width bits x
  · exact Nat.mod_eq_of_lt

theorem add_width (bits x y : Nat) :
    narrow bits (narrow bits x + narrow bits y) = narrow bits (x+y) :=
  (Nat.add_mod x y _).symm

theorem last_wraps (bits : Nat) : narrow bits ((2^bits-1)+1) = 0 := by
  have pos : 0 < 2^bits := Nat.pow_pos (by decide)
  simp [narrow, Nat.sub_add_cancel pos]

-- Checked allocation arithmetic may reject the request. It may never use a
-- wrapped byte count to justify an access to an element.
theorem byte_range (count width limit i offset : Nat)
    (request : count * width < 2^limit) (hi : i < count) (hoff : offset < width) :
    i * width + offset < narrow limit (count * width) := by
  rw [(lossless _ _).mpr request]
  have le := Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at le
  omega

inductive Region where
  | owned
  | stack (frame : Nat)
  | arena (pool : Nat)
  deriving DecidableEq

-- An identity denotes a generation, not an address. Extents are in elements,
-- or bytes for text. Zero denotes retired storage in this nonempty fragment.
def Live (size : Extent) (v : View) := 0 < size v.id ∧ Fits size v
def Whole (size : Extent) (v : View) :=
  Live size v ∧ v.start = 0 ∧ v.len = size v.id

def drop (size : Extent) (id : Nat) : Extent := fun i => if i = id then 0 else size i

def reset (size : Extent) (domain : Nat → Region) (r : Region) : Extent :=
  fun i => if domain i = r then 0 else size i

theorem reset_exact (size : Extent) (domain : Nat → Region) (r : Region) (v : View) :
    Live (reset size domain r) v ↔ Live size v ∧ domain v.id ≠ r := by
  by_cases same : domain v.id = r <;> simp [Live, Fits, reset, same]

theorem frame_end (size : Extent) (domain : Nat → Region) (f : Nat) (v : View)
    (here : domain v.id = .stack f) : ¬ Live (reset size domain (.stack f)) v := by
  simp [reset_exact,here]

theorem arena_end (size : Extent) (domain : Nat → Region) (a : Nat) (v : View)
    (here : domain v.id = .arena a) : ¬ Live (reset size domain (.arena a)) v := by
  simp [reset_exact,here]

-- An aggregate can contain nested borrowed fields. A field path, including
-- array indices, names a header. Replacing one field leaves copies alone.
abbrev Fields := List Nat → Option View
def store (fields : Fields) (path : List Nat) (v : View) : Fields :=
  fun p => if p = path then some v else fields p

theorem other_fields (fields : Fields) (p q : List Nat) (v : View) (diff : q ≠ p) :
    store fields p v q = fields q := by simp [store,diff]

theorem copied_field (size : Extent) (fields : Fields) (p : List Nat) (v w : View)
    (orig : fields p = some v) (independent : v.id ≠ w.id) (live : Live size v) :
    ∃ u, store fields p w p = some w ∧ fields p = some u ∧ Live (drop size w.id) u := by
  exact ⟨v, by simp [store], orig, by simpa [Live, Fits, drop, independent] using live⟩

-- A string borrowed from a subrange is a read-only view. No promise about a
-- NUL terminator or about the encoding follows from this result.
theorem borrow_range (size : Extent) (v : View) (lo hi : Nat) (h : Live size v)
    (bounds : lo ≤ hi ∧ hi ≤ v.len) : Live size (subview v lo hi) := by
  exact ⟨h.1, (project_preserves size (fun _ => true) v lo hi h.2
    (by simp [allowed,bounds])).1⟩

theorem borrowed_ends (size : Extent) (v : View) (lo hi : Nat) :
    ¬ Live (drop size v.id) (subview v lo hi) := by simp [Live,drop,subview]

-- A successful growth may leave the backing in place or move it. A failure
-- leaves the old allocation untouched. The caller must prove the allocator's
-- contract and freshness, including after a prior reset.
def grow (size : Extent) (old fresh n : Nat) : Extent :=
  fun i => if i = fresh then n else drop size old i

theorem grow_owner (size : Extent) (old fresh n : Nat) (pos : 0 < n) :
    Whole (grow size old fresh n) ⟨fresh,0,n⟩ := by
  simp [Whole,Live,Fits,grow,pos]

theorem grow_alias (size : Extent) (old fresh n : Nat) (v : View)
    (prior : Live size v) (capacity : size old ≤ n)
    (newId : old = fresh ∨ size fresh = 0) :
    Live (grow size old fresh n) v ↔ v.id ≠ old ∨ old = fresh := by
  unfold Live Fits at *
  by_cases a : v.id = old
  · by_cases b : old = fresh
    · simp [grow, a, b] at *
      omega
    · simp [grow, drop, a, b]
  · have ne : v.id ≠ fresh := by
      intro eq
      rcases newId with h|h
      · exact a (eq.trans h.symm)
      · rw [eq, h] at prior
        omega
    simp [grow, drop, a, ne, prior]

theorem relocation_invalidates (s : Extent) (owner v : View) (next n : Nat)
    (same : owner.id = v.id) (moved : owner.id ≠ next) :
    ¬ Live (grow s owner.id next n) v := by
  simp [Live, grow, drop, ← same, moved]

end VetStorage
