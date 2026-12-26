import ThorContracts
import ThorLibrary

/- Runtime interface laws on the success path. Integer types have already
   passed the frontend's signedness and width tests. The private allocator,
   renderer and value callbacks are parameters, not axioms about native code. -/
namespace ThorHelpers
open ThorTranslation ThorStorage ThorContracts

-- The helper allows the right endpoint. Only the subsequent operation
-- distinguishes element access from a slice bound.
def bound (n : Nat) (x : Int) (endpoint : Bool) : Option Nat :=
  let i := widen n x
  if outside n i then none
  else if !endpoint && i.toNat ≥ n then none else some i.toNat

theorem normalized (n : Nat) (x : Int) (endOk : Bool) :
    bound n x endOk = some (widen n x).toNat ↔
      -(n : Int) ≤ x ∧ (x < (n : Int) ∨ (endOk ∧ x = (n : Int))) := by
  by_cases h : x < 0 <;> cases endOk <;> simp [bound, outside, widen, h] <;> omega

-- Width is checked before casting. No last-index underflow on an empty
-- array. For dynamic inputs the check is made for each visited index.
def fits (n top : Nat) := n == 0 || decide (n - 1 ≤ top)
theorem loop_type (n top : Nat) : fits n top ↔ ∀ i < n, i ≤ top := by
  simp [fits]
  constructor
  · intro _ i _; omega
  · intro h
    by_cases n = 0
    · exact Or.inl ‹_›
    · have := h (n-1) (by omega)
      omega

-- Generation identity survives physical reuse. Promotion wraps the whole
-- returned tree in a fresh range before the scratch generations retire.
theorem isolated (s : Scratch) (ok : s.checkExit) (take : Nat → Bool)
    (first : Nat) (fresh : ∀ x ∈ s.live, x < first) :
    let result := promote take s.value first
    flatten result = s.value ∧ (roots result).Nodup ∧
      ∀ x ∈ roots result, x ∉ reclaim s ∧ x ∉ s.ids := by
  have h := scratch ok take first
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx
  rw [(rebuild take s.value first).2] at hx
  obtain ⟨i,_,eq⟩ := List.mem_range'.mp hx
  have ge : first ≤ x := by omega
  have absent : x ∉ s.live := fun a => (Nat.not_lt_of_ge ge) (fresh x a)
  constructor
  · exact fun a => absent (List.mem_filter.mp a).1
  · intro a
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp a
    exact absent (h.2.2.2.2.1 v mem).2

-- Scoped cleanup uses the last header and the allocator captured at
-- construction. Dynamic containers carry their own allocator in the header.
structure Slot where
  root : Nat
  embedded : Option Nat
  deriving DecidableEq

def close (saved : Nat) (finalSlot : Option Slot) : List (Nat × Nat) :=
  finalSlot.toList.map fun h => (h.root, h.embedded.getD saved)

def finish (saved : Nat) (initial : Option Slot) (changes : List (Option Slot)) :=
  close saved (changes.foldl (fun _ next => next) initial)

theorem last_slot (saved : Nat) (initial finalSlot : Option Slot) (changes : List (Option Slot)) :
    finish saved initial (changes ++ [finalSlot]) = close saved finalSlot := by
  simp [finish]

-- Field values are already captured by ThorLibrary.format_order. A
-- renderer may produce zero or many bytes. Literals are chunks too.
def appendChunks (render : α → List UInt8) (acc : List UInt8) : List α → List UInt8
  | [] => acc
  | x::xs => appendChunks render (acc ++ render x) xs

theorem format (render : α → List UInt8) (acc : List UInt8) (fields : List α) :
    appendChunks render acc fields = acc ++ fields.flatMap render := by
  induction fields generalizing acc with
  | nil => simp [appendChunks]
  | cons x xs ih => simp [appendChunks, ih]

-- Compose a possibly failing filter/producer with ownership transfer.
-- The transfer action only sees a complete ordered sequence.
theorem transfer_builder (f : ThorControl.Visit) (vs : List Int)
    (finishResult : List Int → ThorSemantics.Cmd) :
    ThorSemantics.bind (ThorControl.builder f [] vs) finishResult =
      ThorSemantics.bind (ThorControl.comprehension f vs) finishResult := by
  rw [ThorControl.finished]

end ThorHelpers
