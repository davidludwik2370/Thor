import P3GeneralRowPlacementCases
import P3GeneralRowAtTransfer

namespace Production.Standard.General.History.Origins.Storage.Tests
open PartC Packages.RowResults
open Packages.Calibration (single store)
open RequestTests (host)
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 2048

-- Use the last real insertion after both appends. Retain its actual
-- prior row and all the unmodified event data for the controls.
def lastPair : Log → Option (Row × Row)
  | (u,_)::(r,b)::tail =>
    match r.op,u.op with
    | some (.transfer _),some (.write _ 16 16) => some (u,r)
    | _,_ => lastPair ((r,b)::tail)
  | _ => none

def finalWrite : Option (List Bool) := do
  let paths ← fromFiles (store saved) host (single saved) 1 100
  let [_,_,branch] := paths | none
  let [(key,first),(dst,last)] := branch.installations | none
  guard (key = dst)
  let (u,r) ← lastPair branch.receipt.events.reverse
  let some (.transfer w) := r.op | none
  let some (.write block _ _) := u.op | none
  let p ← r.site
  let attempt := fun e d x rows i => (installed r e p d w x rows i).isSome
  let old := {u with after := u.before}
  let off := {u with op := some (.write block 0 16)}
  let gap := {u with before := r.before}
  let shallow := {u with routes := [direct dst block []]}
  let later := {u with site := none}
  return [attempt u dst last [first] 1,attempt u dst last [] 1,
    attempt old dst last [first] 1,attempt off dst last [first] 1,
    attempt gap dst last [first] 1,attempt shallow dst last [first] 1,
    attempt later dst last [first] 1,attempt u dst w [first] 1,
    attempt u dst last [last] 1,attempt u p last [first] 1,
    attempt u dst last [first] 0,
    (load u.after block [last,first]).isSome,(load u.after block [first,w]).isSome]

theorem mutations : finalWrite = some (true :: List.replicate 12 false) := by decide +kernel

-- Equal sizes must not collapse distinct allocations from the same helper.
theorem equalSizes :
    installedSizes (substitute saved "other := make([]int, 2)" "other := make([]int, 1)") =
      some [[],[8],[8,8]] := by decide +kernel

end Production.Standard.General.History.Origins.Storage.Tests
