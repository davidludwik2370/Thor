import P3GeneralMixedControls
import P3GeneralMixedJoinedCases
import P3GeneralMixedPublicationCases
namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)
def invalidated : List Files := [
  fieldChange returned "fmt.println(c[0])" "delete(a); fmt.println(c[0])",
  fieldChange returned "fmt.println(c[0])" "delete(c)",
  fieldChange returned "c := tail(b)" "c := tail(b); b := tail(a)",
  fieldChange returned "b := tail(a)" "tail(a)",
  fieldChange movedCase "fmt.println(b[0])" "fmt.println(a[0])",
  fieldChange movedCase "dispose(b)" "dispose(b); dispose(b)",
  fieldChange movedCase "dispose(b)" "dispose(b); fmt.println(b[0])",
  fieldChange movedCase "b := forward(a)" "b := forward(a); dispose(a)",
  fieldChange movedCase "a := fresh()" "fresh()",
  fieldChange projected "copy_first(row, b)" "delete(row)",
  fieldChange projected "copy_first(row, b)" "if !push(&rows, row) { delete(row) }"
]

def forgotten := fieldChange movedCase "dispose(b)" ""
def rowLate := fieldChange projected "copy_first(row, b)"
  "for x in rows { delete(x) }; copy_first(row, b)"
def reordered := fieldChange src ".write(dst), .read(src)" ".read(src), .write(dst)"
def repeatView := fieldChange returned "fmt.println(first(b))" "fmt.println(first(c))"

def changedParameters : List Files := [
  fieldChange movedCase ".take(xs)" ".read(xs)",
  fieldChange returned ".return_view(xs)" ".return_owned",
  fieldChange movedCase ".return_owned})\nforward" ".return_view(xs)})\nforward",
  fieldChange movedCase "dispose(b)" "dispose(a)",
  fieldChange movedCase "dispose(b)" "dispose(b, b)"
]

-- Intervene at the moment of result binding. No fabricated histories
-- are admitted as successful executions by these controls.
def distort (s : Suspended) (v : Datum) : Option (List Bool) := do
  let y ← location v
  let (out,charges) ← publish s [v]
  let some bound := s.pending | none
  let trials := [(publish s []).isNone,(publish s [v,v]).isNone,
    (publish {out with pending := s.pending} [v]).isNone]
  match bound with
  | .flag .. | .bundle .. => none
  | .view k choices =>
    let [src] := choices | none
    let parent ← referent s.cursor s.views src.key []
    let wrong := {s with pending := some (.owner k)}
    let swapped := {s with pending := some (.view k [⟨k,src.site⟩])}
    let replaced := out.cursor.bind k parent.allocation
    return trials ++ [charges.isEmpty, (publish wrong [v]).isNone,
      (publish swapped [v]).isNone, (referent replaced out.views k []).isNone]
  | .owner k =>
    let wrong := {s with pending := some (.view k [⟨k,k⟩])}
    return trials ++ [charges == [(k,y.allocation)],(publish wrong [v]).isNone,
      (referent out.cursor out.views k []).isSome]

def mutations (fs : Files) : Option (List (List Bool)) := do
  let p ← Mixed.read host (input fs .build)
  let script::_ := p.plans | none
  let pts := positions p 500 (beginAt p script)
  let observed := pts.filterMap fun z => do
    let .active s st := (show Mode from z.1.2) | none
    let (.finish (.normal [v]),[]) := (st.current,st.stack) | none
    return (s,v)
  observed.mapM fun (s,v) => distort s v

theorem rejectedSchedules :
    ((invalidated ++ changedParameters ++ [rowLate]).all fun fs =>
      (Mixed.read host (input fs .build)).isNone) := by decide +kernel

theorem certifiedCleanup :
    openCharges forgotten = some [(2,1),(0,0)] ∧
    (events forgotten).isNone ∧
    events reordered = some [[],sequenceOfCalls] ∧
    answers repeatView = some [(printed ["39","39"],0),(printed ["39","39"],0)] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem changedResult :
    mutations returned = some (List.replicate 2 (List.replicate 7 true)) ∧
    mutations movedCase = some (List.replicate 2 (List.replicate 6 true)) := by
  constructor <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
