import ThorCompositionPilot
import ThorTree

/- Core 8.3. Native representations and contextual constants. Source
   representability is a mathematical range. Target representability
   uses the actual bit round trip. The two tests must agree. -/
namespace ThorScalarOps
open ThorFrontInfer (Ty underlying)
open ThorCore (Machine reprInt)
open ThorLocalTyping (atom boolean intLiteral)
open ThorValues (Format)

structure Mode where
  bits : Nat
  signed : Bool
  deriving DecidableEq, Repr

def Mode.machine (m : Mode) : Machine := ⟨m.bits-1,m.signed⟩

def plainWidth (word : ThorTyped.WordSize) (name : String) : Option Mode :=
  let n := match word with | .w32 => 32 | .w64 => 64
  match name with
  | "int" => some ⟨n,true⟩
  | "uint" | "uintptr" => some ⟨n,false⟩
  | "i8" => some ⟨8,true⟩
  | "u8" | "byte" => some ⟨8,false⟩
  | "i16" => some ⟨16,true⟩
  | "u16" => some ⟨16,false⟩
  | "i32" | "rune" => some ⟨32,true⟩
  | "u32" => some ⟨32,false⟩
  | "i64" => some ⟨64,true⟩
  | "u64" => some ⟨64,false⟩
  | "i128" => some ⟨128,true⟩
  | "u128" => some ⟨128,false⟩
  | _ => none

def storageName (s : String) :=
  let base := (s.dropEnd 2).toString
  if (s.endsWith "le" || s.endsWith "be") &&
      ["i16","u16","i32","u32","i64","u64","i128","u128","f16","f32","f64"].contains base
  then base else s

def width (word : ThorTyped.WordSize) (t : Ty) : Option Mode :=
  match underlying t with
  | .atom s false => plainWidth word (storageName s)
  | _ => none

def format (t : Ty) : Option Format := do
  let .atom s false := underlying t | none
  match storageName s with
  | "f16" => some .half
  | "f32" => some .single
  | "f64" => some .double
  | _ => none

def inside (m : Machine) (x : Int) : Prop :=
  let h := (2:Int)^m.high
  if m.signed then -h ≤ x ∧ x < h else 0 ≤ x ∧ x < 2*h

instance (m x) : Decidable (inside m x) := by unfold inside; dsimp; infer_instance

def store (m : Machine) (n : Int) :=
  let u := n % (2^(m.high+1) : Int)
  if m.signed && decide (2*u ≥ (2:Int)^(m.high+1)) then u - 2^(m.high+1) else u

theorem storage (m : Machine) (n : Int) : store m n = reprInt m n := by
  unfold store reprInt ThorExpr.bits
  simp only [Int.pow_succ,Bool.and_eq_true,decide_eq_true_eq]
  split <;> split <;> simp_all <;> omega

theorem roundTrip (m : Machine) (n : Int) : store m n = n ↔ inside m n := by
  rw [storage]
  constructor
  · intro eq
    rw [← eq]
    exact ThorCore.fits m n
  · intro ok
    unfold inside at ok
    unfold reprInt ThorExpr.bits
    simp only [Int.pow_succ]
    have pos : 0 < (2 : Int)^m.high := Int.pow_pos (by decide)
    cases eq : m.signed <;> simp [eq] at ok ⊢
    · exact Int.emod_eq_of_lt ok.1 (by omega)
    by_cases neg : n < 0
    · have rem := Int.emod_eq_of_lt (a := n + 2^m.high*2) (b := 2^m.high*2) (by omega) (by omega)
      rw [Int.add_emod_right] at rem
      rw [rem]
      split <;> omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      split <;> omega

-- An untyped integer must be representable. Wrapping applies to explicit
-- runtime conversion and arithmetic, never to a rejected literal.
def contextual (native : Bool) (m : Machine) (n : Int) : Option Int :=
  if native then (if store m n == n then some (store m n) else none)
  else if inside m n then some n else none

theorem conversion (m : Machine) (n : Int) : contextual true m n = contextual false m n := by
  simp only [contextual,↓reduceIte,Bool.false_eq_true,beq_iff_eq]
  by_cases h : store m n = n
  · simp [h,(roundTrip m n).mp h]
  · simp [h,← roundTrip]

theorem accepted (b : Bool) (m : Machine) (n y : Int) :
    contextual b m n = some y ↔ inside m n ∧ n = y := by
  cases b <;> try rw [conversion]
  all_goals simp [contextual]

def coerce (native : Bool) (w : ThorTyped.WordSize) (src dst : Ty) (n : Int) : Option Int := do
  if src == dst then return n
  guard (src == intLiteral)
  let m ← width w dst
  contextual native m.machine n

theorem coercion (w src dst n) : coerce true w src dst n = coerce false w src dst n := by
  simp only [coerce,conversion]

theorem noRetag {src dst n y w b} (diff : src ≠ dst)
    (ok : coerce b w src dst n = some y) :
    src = intLiteral ∧ ∃ m, width w dst = some m ∧ inside m.machine n ∧ n = y := by
  simp [coerce,diff,guard,bind,Option.bind_eq_some_iff,accepted] at ok
  simpa [and_assoc] using ok

inductive Unary where | plus | neg | complement deriving DecidableEq, Repr
inductive Binary where
  | add | sub | mul | div | rem | mod | pow | left | right | band | bor | xor | clear
  deriving DecidableEq, Repr

def repr (native : Bool) := if native then store else reprInt

def unary (b : Bool) (m : Machine) (op : Unary) (x : Int) :=
  repr b m (match op with | .plus => x | .neg => -x | .complement => -1-x)

theorem one (m op x) : unary true m op x = unary false m op x := by
  simp [unary,repr,storage]

-- Shifts are on the left operand's width. Discarded high bits cannot
-- change the result. Avoid constructing 2^y when y is greater than the
-- whole operand width. The counts here are unsigned.
def low (m : Machine) (x : Int) := (ThorExpr.bits (m.high+1) x).toNat
def binary (native : Bool) (m : Machine) (op : Binary) (x y : Int) : Option Int :=
  let save := fun n => some (repr native m n)
  match op with
  | .add => save (x+y)
  | .sub => save (x-y)
  | .mul => save (x*y)
  | .div => if y == 0 then none else save (x.tdiv y)
  | .rem => if y == 0 then none else save (x - x.tdiv y * y)
  | .mod => if y == 0 then none else save (if y < 0 then -((-x) % (-y)) else x % y)
  | .pow => if y < 0 then none else some (ThorValues.ipow native m x y.toNat)
  | .left => if y < 0 then none else save (if y.toNat > m.high then 0 else x * 2^y.toNat)
  | .right => if y < 0 then none else save (x / 2^(min y.toNat (m.high+1)))
  | .band => save (Int.ofNat (low m x &&& low m y))
  | .bor => save (Int.ofNat (low m x ||| low m y))
  | .xor => save (Int.ofNat (low m x ^^^ low m y))
  | .clear => save (Int.ofNat (low m x &&& low m (-1-y)))

theorem two (m op x y) : binary true m op x y = binary false m op x y := by
  have same : repr true = repr false := funext fun m => funext (storage m)
  cases op <;> simp only [binary,same,ThorValues.powered]

end ThorScalarOps
