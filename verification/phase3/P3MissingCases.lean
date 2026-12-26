import P3MissingProofs
import P3DriverCases
import P3PackageTests

namespace Production.Standard.Packages.Missing.Tests
open PartC Physical
open ThorShipReads (World run)
open RequestTests (host)
open Reviewed.Tests (prepared)
open Load.Bound (driver early)
open Load.Bound.Tests (fixture replay attempt)
set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 28000000

def pair := "package main\nimport \"calc\"\nimport z \"absent\" / value\nmain :: proc() {}\n"
def single := "package main\nimport \"calc\"\nmain :: proc() {}\n"
def child := "package calc\nimport \"other\"\nx :: 1\n"
def sibling : Origin := ("/p/absent","/p/main.thor",27,44)
def nested : Origin := ("/p/calc/other","/p/calc/math.thor",13,27)
def root (raw : String) (action : ThorShipPlan.Action) : Input :=
  ⟨"/p",[ThorShipPlan.name action],[],[],Packages.Tests.disk raw child ""⟩

def result (raw : String) (w : World) (n : Nat) :=
  detected w host (prepared raw .build) n

def answer (x : Input) : Option (List Cause) := do
  let .refused ds ← replay (driver (early fixture)) attempt 10 (.options x) | none
  return ds.map Production.cause

def missingDirect (w : World) : World
  | .binding "/p/calc" => some .missing
  | q => w q

def absent (w : World) : World
  | .binding "/p/calc" => none
  | q => w q

def graph := effective (root pair .build)
-- No report from an arbitrary prefix. At the stopping point, an
-- absent sibling takes priority over the child of a resolved import.
example : result pair graph 1 = none := by decide +kernel
theorem siblingRead : result pair graph 2 = some sibling := by decide +kernel
example : result pair graph 5 = some sibling := by decide +kernel
example : result single (effective (root single .vet)) 2 = some nested := by decide +kernel
example : result pair (missingDirect graph) 1 =
    some ("/p/calc","/p/main.thor",13,26) := by decide +kernel
example : result pair (absent graph) 1 = none := by decide +kernel
example : run (absent graph) (first [("/p/calc",sibling.2),sibling]) = none := by decide +kernel
example : run graph (first [sibling,nested]) = some (some sibling) := by decide +kernel
example : run graph (first [nested,sibling]) = some (some nested) := by decide +kernel

-- Reparse through actual packets. A fallback that blames the queue
-- head has a different phase, rule, position and secondary cause.
theorem buildReport : answer (root pair .build) = some [cause sibling] := by decide +kernel
example : answer (root single .vet) = some [cause nested] := by decide +kernel
example : answer (root pair .run) = some [cause sibling] := by decide +kernel

theorem executed :
    ∃ ds, execute (Load.loader (driver (early fixture))) attempt (root pair .build) =
      .refused ds ∧ ds.map Production.cause = [cause sibling] := by
  have read := buildReport
  unfold answer at read
  simp only [bind,Option.bind_eq_some_iff] at read
  obtain ⟨out,ok,same⟩ := read
  cases out with
  | refused ds => exact ⟨ds,reached (Load.Bound.Tests.runs ok),Option.some.inj same⟩
  | _ => contradiction

theorem required (more : Flow.Source) :
    Flow.resolve graph [] (extend more host (prepared pair .build)) =
      some (.invalid (cause sibling) []) := decision siblingRead more []

end Production.Standard.Packages.Missing.Tests
