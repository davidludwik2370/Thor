import P3TypeProofs
import P3Ordinary
import P3CalibrationCases

namespace Production.Standard.Calls.Parallel
open PartC
set_option autoImplicit false

-- The runtime consumes exactly the prefix built for the assignment.
-- The surrounding activation and the in-progress enclosing expression
-- are arbitrary. No shared access or cleanup occurs at this step.
theorem operands (ps : List (Datum × Option Datum)) (vs : List Datum)
    (s : State) (code : List Step) (pending : List (Site × Site))
    (outer : List Scope) (fs : Package)
    (ready : s.frame.stack = (ps.map Prod.fst).reverse ++ ((places ps).reverse ++ vs)) :
    advance s (.arrange (pattern ps)) code pending outer fs =
      some (.advance none none ⟨{s.frame with scopes := ⟨code,pending⟩::outer, stack := commits ps ++ vs},s.saved⟩) := by
  simp only [advance,ready,captured]
  rfl

-- Rebinding a header before this commit has no influence on the saved
-- window. In particular, the generation passed to the store is the one
-- retained when evaluating the destination.
theorem preserved (w : Window) (p : Site) (v : BitVec 64) (vs : List Datum)
    (s : State) (code : List Step) (pending : List (Site × Site))
    (outer : List Scope) (fs : Package)
    (ready : s.frame.stack = .number v :: .view w :: vs) (size : 8 ≤ w.size) :
    advance s (.store p) code pending outer fs =
      some (.store p w 0 (Pilot.encode v)
        ⟨{s.frame with scopes := ⟨code,pending⟩::outer, stack := vs},s.saved⟩) := by
  simp [advance,ready,Nat.not_lt.mpr size]

-- The final field write wins inside its interval and preserves every
-- other byte of the *current* record, including earlier field writes.
theorem overlap (s : State) (slot p : Site) (field : Field) (raw : Value)
    (v : Datum) (vs : List Datum) (code : List Step) (pending : List (Site × Site))
    (outer : List Scope) (fs : Package) {bits : ThorInput.Bytes}
    (ready : s.frame.stack = v::vs)
    (live : s.frame.cells.lookup slot = some (.record raw))
    (ok : insertField raw.bits (field,v) = some bits) :
    let f := {s.frame with scopes := ⟨code,pending⟩::outer}
    advance s (.patch p slot field) code pending outer fs =
      some (.advance p none ⟨{f.write slot (.record {raw with bits}) with stack := vs},s.saved⟩) ∧
    bits.length = raw.bits.length ∧
    ∃ val, encode v = some val ∧
      (bits.drop field.offset).take field.ty.width = val.bits ∧
      bits.take field.offset = raw.bits.take field.offset ∧
      bits.drop (field.offset + field.ty.width) = raw.bits.drop (field.offset + field.ty.width) := by
  obtain ⟨size,val,enc,_,_,mid,before,after⟩ := stored ok
  exact ⟨by simp [advance,ready,live,ok],size,val,enc,mid,before,after⟩

end Production.Standard.Calls.Parallel

namespace Production.Standard.Packages.Calibration
open PartC Flow
open RequestTests (host)
open Reviewed.Tests (prepared ask)
set_option autoImplicit false

-- Keep all related locations, even when a single statement produces
-- multiple independent diagnoses. This does not discard a later error
-- to make the single-cause calibration applicable.
def diagnoses (text : String) : Option (List Cause) :=
  (visit text).map fun g => g.code.flatMap (fun f => f.2.errors)

theorem denied {t : Tools} {more : Source} {a : Attempt} {act text c cs}
    (bad : diagnoses text = some (c::cs))
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (platform : a.platform = host) (fair : Schedule.Fair a.choices)
    (member : act ∈ [.build,.run,.vet]) (ready : Calls.Tests.supports t text act) :
    Reviewed.Denial t a (ask text act) (c::cs) := by
  obtain ⟨program,hit,detail⟩ := Option.map_eq_some_iff.mp bad
  have request : Client.Request (ask text act) (prepared text act).command act := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  apply Reviewed.denial (opt := (prepared text act).settings host) correct fair _ member request
  rw [platform,first more member ready hit]
  simp only [Program.plan,detail,resolve,Option.map]

end Production.Standard.Packages.Calibration
