import CleanupRows
import CleanupReturnChecks
import CleanupValues

namespace Practical.Cleanup.RowChecks
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Resolved.Core.Nested Contracts.Rows
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

def binder : Site := ("example",1,1)
def input : Contracts.Component := ⟨"rows",binder,.rows⟩
def promise (take : Bool) : Contracts.Demand :=
  let c : Contracts.Clause := if take then ⟨.consume,["rows"],some ⟨"ok",true⟩,binder⟩
                             else ⟨.drain,["rows"],none,binder⟩
  ⟨input,c,none⟩
def source (take : Bool) (xs : List Command) : Contracts.Rows.Procedure :=
  ⟨⟨[input],[],if take then some "ok" else none⟩,["rows"],[promise take],xs,binder,8⟩
def eachRow := Command.each binder binder binder
def release (late : Bool) := Command.release binder binder late
def leave (status : Bool) := Command.leave binder (some (.literal status))
def consume (ok : Bool) := source true
  [if ok then .branch binder (.literal true) [release true,eachRow,leave true] []
   else leave false]

-- plan
#guard (audit (source false [eachRow])).any List.isEmpty &&
  (audit (consume true)).any List.isEmpty && (audit (consume false)).any List.isEmpty &&
  [source false [eachRow,release false], source false [], source false [eachRow,eachRow],
   source true [release false,eachRow,leave true],source true [eachRow,leave true],
   source true [eachRow,release true,leave false],source true [leave true,eachRow,release false],
   source true [release true,eachRow,release true,leave true]].all
    (fun proc => (audit proc).any (fun problems => !problems.isEmpty))

def a := claim Cases.empty 3 0 (Pilot.encode 8)
def b := claim a.2 4 0 (Pilot.encode 9)
def table (items : List Window) := do
  let data ← pack 0 (items.map (item 0))
  return claim b.2 5 0 data

def inspect (xs : List Window) (program : Contracts.Rows.Procedure) := do
  let (base,h) ← table xs
  let ws ← owners h base
  let [s] ← exits program | none
  let k := applyTable h base ws (s.actions binder)
  return (Flow.endable k base,ws.map (Flow.endable k))

-- tableOrder
#guard inspect [b.1,a.1] (source false [eachRow]) == some (true,[false,false]) &&
  inspect [b.1,a.1] (consume true) == some (false,[false,false]) &&
  inspect [b.1,a.1] (consume false) == some (true,[true,true]) &&
  inspect [] (consume true) == some (false,[]) &&
  (inspect [a.1,a.1] (consume true)).isNone &&
  (inspect [{a.1 with owner := none}] (consume true)).isNone

-- A scratch value survives several reads. Late cleanup can occur only
-- after the final use. Returning an allocated copy is also legal.
open Program Cases
def stringResult (finish : Cmd) :=
  seq [one (.temp 3),touch (.temp 3),touch (.temp 3),finish]
-- tempUse
#guard verify (stringResult (free (.temp 3))) &&
  !verify (stringResult (seq [free (.temp 3),touch (.temp 3)])) &&
  verify (stringResult (publish [.temp 3])) true &&
  !verify (stringResult (seq [later (.temp 3),publish [.temp 3]])) true

end Practical.Cleanup.RowChecks
