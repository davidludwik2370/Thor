import P3GeneralRowPlace
import P3RowCases

namespace Production.Standard.General.Resolved.Core.Transfer.Tests
open PartC Control
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000

def start := claim ⟨Literal.initial,1⟩ 41 7 (Pilot.encode 42)
def dest : Ref := ⟨53,2,8⟩
def storage : Value := ⟨"rows",List.replicate 32 0,[(0,⟨9,3,0⟩),(24,⟨11,4,0⟩)]⟩
def q := capture dest start.1 8
def h := Flow.reissue start.2 start.1.base 7
def copied := install h dest storage q

theorem interior :
    (copied.bind fun v => receive h dest v q) = some (Flow.successor start.1 7) ∧
    (copied.map (·.references)) = some (storage.references ++ [(8,start.1.base)]) ∧
    copied.map (·.bits.length) = some 32 ∧
    (copied.bind fun v => install h dest v q) = none ∧
    (copied.bind fun v => Nested.decode 0 true (bytesAt 8 v 8 16 "slice-header")) =
      some (Fixed.borrow start.1) := by decide +kernel

def attempt (state : Heap) (receipt : Receipt) (place : Ref := dest) :=
  copied.bind fun v => receive state place v receipt

theorem stale :
    attempt start.2 q = none ∧
    attempt h (capture dest start.1 7) = none ∧
    attempt h q ⟨53,3,8⟩ = none ∧
    attempt h q ⟨54,2,8⟩ = none ∧
    attempt h q ⟨53,2,0⟩ = none ∧
    attempt h {q with bytes := 0} = none ∧
    attempt (retire h start.1.base) q = none ∧
    attempt (Flow.reissue h start.1.base 8) q = none := by decide +kernel

def change (i : Nat) (b : Nat) :=
  copied.bind fun v => receive h dest (Production.overwrite 8 v i ⟨"byte",[b],[]⟩) q

theorem collision :
    change 9 0 = none ∧ change 16 0 = none ∧ change 24 1 = some q.owner ∧
    install h dest {storage with references := [(1,⟨1,2,0⟩)]} q = none ∧
    install h dest {storage with references := [(23,⟨1,2,0⟩)]} q = none ∧
    install h dest {storage with bits := List.replicate 23 0} q = none ∧
    install h dest {storage with bits := storage.bits.set 16 1} q = none := by decide +kernel

-- Even if the initial generation and slot have all-zero identifiers,
-- deleting the relocation changes the meaning to an absent header.
def zero := claim ⟨Literal.initial,0⟩ 0 0 ⟨"empty",[],[]⟩
def empty := capture dest zero.1 0
theorem zeroLength :
    receive zero.2 dest storage empty = none ∧
    ((install zero.2 dest storage empty).bind fun v => receive zero.2 dest v empty) =
      some zero.1 ∧
    ((install zero.2 dest storage empty).bind fun v => install zero.2 dest v empty) =
      none := by decide +kernel

def exits (name : String) : Option (List (Option Bool × Bool × Bool)) := do
  let p ← Packages.RowExample.atName name
  let [] ← Contracts.Rows.audit p | none
  let [d] := p.obligations | none
  let dst ← d.destination
  let paths ← Contracts.Rows.exits p
  paths.mapM fun x => do
    let (k,after) ← Contracts.Rows.applyInsert start.2 start.1 ⟨dst,[],some 1⟩
      (x.actions d.input.binder)
    let got := (install k dest storage q).bind fun v => receive k dest v q
    guard (after.items == got.toList)
    return (x.value,Flow.endable k start.1,got == some q.owner)

theorem conditional :
    exits "put" = some [(some false,true,false),(some true,false,true)] ∧
    exits "push" = some [(some false,true,false),(some true,false,true)] := by
  decide +kernel

end Production.Standard.General.Resolved.Core.Transfer.Tests
