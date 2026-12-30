import P3GeneralFileRules
import P3GeneralStage
import P3Argv

namespace Practical.CheckedFn.Profile
open PartC Production Production.Standard Production.Standard.General
set_option autoImplicit false

structure Mode where
  dialect : Site → Option Dialect.Source
  compatible : Bool
  checked : Bool
  assertions : Bool

def fromFiles (active : List Frontend.Unit) (c : Argv.Command) : Mode :=
  ⟨Source.FileRules.atSite active,c.has "--odin-compatible",
    !c.flags.contains "-no-bounds-check",!c.flags.contains "-disable-assert"⟩

local instance (a : Sequence) : Decidable a.Fits := inferInstanceAs (Decidable (a.count * a.stride ≤ a.backing.size))

def select (m : Mode) (p : Site) (a : Sequence) (i : Int) := do
  let d ← m.dialect p
  guard (decide a.Fits)
  Dialect.select d m.compatible m.checked p a .item [i]

variable {m : Mode} {p : Site} {a b : Sequence} {d : Dialect.Source} {i : Int}

theorem location {fs c} (same : Source.FileRules.atSite fs p = some d)
    (fits : a.Fits) :
    select (fromFiles fs c) p a i =
      Dialect.select d (c.has "--odin-compatible") (!c.flags.contains "-no-bounds-check")
        p a .item [i] := by simp [select,fromFiles,same,fits,guard]

theorem interval (same : m.dialect p = some d) (fits : a.Fits) :
    (∃ v, select m p a i = some (.selected v)) ↔
      (if d.nativeBounds m.compatible then 0 else -(a.count : Int)) ≤ i ∧
        i < (a.count : Int) := by
  simp only [select,same]
  simpa [fits,guard] using Dialect.valid d m.compatible m.checked p fits i

theorem protectedRead (same : m.dialect p = some d) (fits : a.Fits)
    (checked : m.checked)
    (bad : i < (if d.nativeBounds m.compatible then 0 else -(a.count : Int)) ∨
      (a.count : Int) ≤ i) : select m p a i = some (.trapped p) := by
  simpa [select,same,fits,guard,checked] using (Dialect.invalid d m.compatible p fits i bad).1

theorem exactWindow (same : m.dialect p = some d)
    (got : select m p a i = some (.selected b)) :
    a.Fits ∧ a.backing.project ((Calls.position a.count i).toNat*a.stride)
      a.stride a.backing.mutable = some b.backing ∧ b.count = 1 ∧ b.stride = a.stride := by
  by_cases fits : a.Fits
  · have selected : Dialect.select d m.compatible m.checked p a .item [i] = some (.selected b) := by
      simpa [select,same,fits,guard] using got
    have key := (Dialect.precise.mp selected).2
    unfold Sequence.checked at key
    split at key
    · contradiction
    · have cut := Sequence.cutExact.mp (show a.cut (Calls.position a.count i)
        (Calls.position a.count i + 1) = some b from key)
      have one : ∀ j : Int, j + 1 - j = 1 := by intro j; omega
      exact ⟨fits,by simpa [one] using cut.2.2.2⟩
  · simp [select,same,fits,guard,failure] at got

-- Neither storage exhaustion nor an overflowing product is a successful
-- allocation. Zero-width cases are distinct from service failure.
inductive Request where
  | allocate (bytes : Nat)
  | stop
  deriving DecidableEq

def reserve (limit : Nat) (count : Int) (stride : Nat) (available : Bool) :=
  if 0 ≤ count ∧ count.toNat * stride ≤ limit ∧ available then
    Request.allocate (count.toNat * stride)
  else .stop

theorem size {limit count stride available bytes} :
    reserve limit count stride available = .allocate bytes ↔
    0 ≤ count ∧ count.toNat * stride ≤ limit ∧ available ∧ count.toNat * stride = bytes := by
  unfold reserve
  split <;> simp_all <;> grind

end Practical.CheckedFn.Profile
