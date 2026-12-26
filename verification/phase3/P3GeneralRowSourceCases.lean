import P3GeneralRowReplay
import P3RowExecutionTests

namespace Production.Standard.General.History.Origins.Examples
open PartC Packages.RowResults
open Packages.Calibration (single store)
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

def capture (text : String) (n : Nat) : Option Report := Origins.source (store text) host (single text) 1 n

def transfers (rows : List Row) :=
  rows.filterMap fun step =>
    match step.op with
    | some (.transfer w) => some w.base.object
    | _ => none

def drops (rows : List Row) :=
  rows.filterMap fun step =>
    match step.op with
    | some (.release w) => some w.base.object
    | _ => none

def summary (text : String) (n : Nat := 100) : Option (List (Nat × Nat)) := do
  let report ← capture text n
  guard (report.all fun (_,a) => decide (a.result = Stop.returned [] ∧ a.shared = Literal.initial))
  return report.map fun x => ((transfers x.1).length,(drops x.1).length)

theorem allBranches :
    summary demo = some [(1,5),(2,6)] ∧
    summary saved = some [(1,6),(2,7),(3,7)] := by decide +kernel

def snapshots (text : String) : Option (List (List (Route × Option Nat))) := do
  let report ← capture text 100
  return report.map fun (x : List Row × Flow.Answer) => x.1.filterMap fun row => do
    let [route] := row.routes | none
    guard (!route.lineage.isEmpty)
    return (route.path,route.epoch)

theorem borrowed :
    snapshots before = some (List.replicate 2
      [([Projection.backing,.item 0],some 0),([.backing,.item 0],some 0)]) ∧
    (capture after 100).isSome = false ∧ (capture before 1).isSome = false :=
  by decide +kernel

end Production.Standard.General.History.Origins.Examples
