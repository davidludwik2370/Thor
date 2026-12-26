import P3GeneralCallPolicy
import P3GeneralMaterialize
import P3GeneralCallbackBinding
import P3Work

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- How much storage must accompany a value across the host boundary?
-- A layout here is the representation after instantiation. Distinct
-- nominal types keep their identity for selection, before this test.
inductive Storage where
  | fixed | literal | backing | localOnly
  deriving DecidableEq

def combine : Storage → Storage → Storage
  | .localOnly, _ | _, .localOnly => .localOnly
  | .backing, _ | _, .backing => .backing
  | .literal, _ | _, .literal => .literal
  | .fixed, .fixed => .fixed

-- Only recognized native atoms receive a classification. A missing
-- representation leaves a derivation open, even in a discarded field
-- of an otherwise supported union.
def atom (n : String) : Option Storage :=
  if ["string","#big.Integer","#big.Rational"].contains n then some .literal
  else if (Constants.numeric n).isSome ||
      ["bool","b8","b16","b32","b64","uintptr","rune","f16","f32","f64",
       "complex32","complex64","complex128","quaternion64","quaternion128","quaternion256"].contains n ||
      ["i16","i32","i64","i128","u16","u32","u64","u128","f16","f32","f64"].any
        (fun base => n == base ++ "le" || n == base ++ "be")
    then some .fixed
  else if ["rawptr","cstring","cstring16","string16","typeid","any"].contains n then some .localOnly
  else none

abbrev Layouts := Callee → Option Ground

-- Public inputs and materialized results traverse the same layout.
-- A known pure callback can be consumed by the host but cannot be
-- serialized back. An owned dynamic result has the opposite rule.
inductive Boundary where
  | input | result
  deriving DecidableEq

-- A fixed-capacity array has an inline representation with a logical
-- length. Preserve its capacity and identity apart from plain arrays.
def bounded (n : Nat) (t : Ground) : Ground :=
  .aggregate "fixed-capacity" [("len",.native "int"),("storage",.fixed n t)]

mutual
inductive Shape (types : Layouts) (side : Boundary) : Ground → Storage → Prop where
  | scalar {name s} : atom name = some s → Shape types side (.native name) s
  | named {key t s} : types key = some t → Shape types side t s → Shape types side (.declared key) s
  | array {n t s} : Shape types side t s → Shape types side (.fixed n t) s
  | slice {t s} : Shape types side t s → Shape types side (.slice t) (combine .backing s)
  | dynamic {t s} : Shape types side t s → Shape types side (.dynamic t)
      (if side = .input then .localOnly else combine .backing s)
  | boundedArray {n t s} : Shape types side t s → Shape types side (bounded n t)
      (if side = .input then .localOnly else s)
  | map {k v} : Shape types side (.map k v) .localOnly
  | set {t} : Shape types side (.set t) .localOnly
  | aggregate {tag fs s} : tag ∈ ["struct","union"] → Members types side fs s →
      Shape types side (.aggregate tag fs) s
  | address {many t} : Shape types side (.pointer many t) .localOnly
  | callback {fn cc args rs} : Shape types side (.callable fn cc args rs)
      (if side = .input ∧ fn = true ∧ cc = "odin" then .fixed else .localOnly)

inductive Members (types : Layouts) (side : Boundary) : List (String × Ground) → Storage → Prop where
  | nil : Members types side [] .fixed
  | cons {name t rest a b} : Shape types side t a → Members types side rest b →
      Members types side ((name,t)::rest) (combine a b)
end

-- The public type starts at level zero. Count a visit to an element,
-- a field or a variant, never the number of siblings or aliases.
-- The finite witness also handles a recursive layout through a slice.
inductive LayoutPath (types : Layouts) : Ground → Nat → Prop where
  | root {t} : LayoutPath types t 0
  | named {k t n} : types k = some t → LayoutPath types t n → LayoutPath types (.declared k) n
  | array {m t n} : LayoutPath types t n → LayoutPath types (.fixed m t) (n+1)
  | slice {t n} : LayoutPath types t n → LayoutPath types (.slice t) (n+1)
  | dynamic {t n} : LayoutPath types t n → LayoutPath types (.dynamic t) (n+1)
  | boundedArray {m t n} : LayoutPath types t n → LayoutPath types (bounded m t) (n+1)
  | field {tag fs name t n} : tag ∈ ["struct","union"] → (name,t) ∈ fs →
      LayoutPath types t n → LayoutPath types (.aggregate tag fs) (n+1)

-- An actual path past the public limit rules out transfer even when
-- the value is empty. Lack of a declared layout is not such a path.
def Transfer (types : Layouts) (side : Boundary) (t : Ground) (s : Storage) : Prop :=
  (LayoutPath types t 25 ∧ s = .localOnly) ∨ (¬LayoutPath types t 25 ∧ Shape types side t s)

theorem depthLimit {types side t s} (path : LayoutPath types t 25)
    (ok : Transfer types side t s) : s = .localOnly :=
  ok.elim And.right (fun h => (h.1 path).elim)

def inputTypes (types : Layouts) (h : Header) :=
  ∀ f ∈ h.inputs, ∃ s, Transfer types .input f.param.type s ∧ s ≠ .localOnly

-- A contextless procedure has no context for allocating its result.
-- Conventions here use the normalized spelling from the linked header.
def atCall (convention : String) (s : Storage) :=
  if convention == "odin" || s == .fixed then s else .localOnly

-- A constant binding and an explicit #run are independent. A forced
-- call can feed a runtime allocation, but that allocation cannot become
-- the backing of an Odin constant.
def portable (constant : Bool) : Storage → Bool
  | .fixed | .literal => true
  | .backing => !constant
  | .localOnly => false

theorem needsContext {cc s constant} (usable : portable constant (atCall cc s)) :
    cc = "odin" ∨ s = .fixed := by
  apply Classical.byContradiction
  intro absent
  simp [atCall,absent,portable] at usable

theorem fixedFields (a b) :
    combine a b = .fixed ↔ a = .fixed ∧ b = .fixed := by
  cases a <;> cases b <;> decide

theorem allFields (constant a b) :
    portable constant (combine a b) = (portable constant a && portable constant b) := by
  cases a <;> cases b <;> cases constant <;> decide

end Production.Standard.General.Source.Sequence.Fold


