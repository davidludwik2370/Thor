import P3GeneralRowAllocated
import P3GeneralRowRepeatedCalls

namespace Production.Standard.General.History.Origins.Storage.Growth.Controls
open PartC Source.Tests
open Packages.Calibration (single store)
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 140000000
set_option synthInstance.maxSize 2048

def mutations : Option (List Bool) := do
  let program ← Source.select (store many) host (single many) 1
  let code ← program.plans.getLast?
  let b ← Source.check program 10 250 code
  let [(row,names)] := b.receipt.events.filter (fun x =>
    match x.1.op with
    | some (.relocate _) => true
    | _ => false) | none
  let some (.relocate old) := row.op | none
  let [a] := row.routes | none
  let dst := a.localSlot.declared.1
  let before := b.installations.take 8
  let xs := prefixOf before dst
  let stale := {row with after := row.before}
  let wrong := {row with after := {row.after with next := row.before.next}}
  let clipped := {row with routes := [direct dst old [.item 0]]}
  let truncated := {row with before := {row.before with next := old.base.generation}}
  let some fresh := issued row | none
  let unchanged := (load row.after fresh xs).isSome
  return [(audit code before row names).isSome,unchanged,
    (audit code before stale names).isSome,(audit code before wrong names).isSome,
    (audit code before clipped names).isSome,(audit code before truncated names).isSome,
    (audit code before.reverse row names).isSome,(audit code [] row names).isSome,
    (audit [] before row names).isSome,(load row.after old xs).isSome,
    (load row.before fresh xs).isSome,(changed row dst old (xs.drop 1)).isSome]

theorem generation : mutations = some (true :: true :: List.replicate 10 false) :=
  by decide +kernel

end Production.Standard.General.History.Origins.Storage.Growth.Controls
