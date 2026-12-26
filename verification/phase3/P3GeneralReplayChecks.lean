import P3GeneralIntersections
import P3RowSound
import P3NumberCases

namespace Production.Standard.General.Reference.Surface.Compare
open PartC Packages Packages.Replay
open RequestTests (host)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 65000000

-- Use the request's own file world and entry. Every allocation
-- outcome must run through the same machine and leave the same
-- observation. A missing decision or an empty list has no reading.
def rows (fs : Files) :=
  rowDecision (Physical.effective (ask fs .build)) host (input fs .build) 64

open Contracts.Rows

def rowRun (hs : Caller.Helpers) (scripts : List (List Caller.Op)) (xs : List Caller.Op) :=
  Flow.finish (m := Caller.machine scripts (Caller.invoke hs)) 8000
    (Caller.beginState scripts (Caller.invoke hs) xs)

def rowAnswer (fs : Files) : Option Flow.Answer := do
  let .accepted hs scripts ← rows fs | none
  let first ← scripts.head?
  let result ← rowRun hs scripts first
  guard (scripts.all (fun xs => decide (rowRun hs scripts xs = some result)))
  return result

theorem rowPaths {fs a} (ok : rowAnswer fs = some a) :
    ∃ hs scripts, rows fs = some (.accepted hs scripts) ∧ scripts ≠ [] ∧
      ∀ xs ∈ scripts, rowRun hs scripts xs = some a := by
  unfold rowAnswer at ok
  obtain ⟨j,found,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases j with
  | invalid _ => contradiction
  | accepted hs scripts =>
    obtain ⟨xs,first,more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨v,_,last⟩ := Option.bind_eq_some_iff.mp more
    simp [guard] at last
    split at last
    · rename_i each
      cases last
      refine ⟨hs,scripts,found,?_,each⟩
      rintro rfl
      contradiction
    · contradiction

-- Read the original prepared input. A deterministic replay of choice
-- zero witnesses a possible execution, including successful allocation.
-- It cannot stand in for agreement on allocation failure.
def numericAnswer (fs : Files) : Option Flow.Answer := do
  let ops ← Numbers.recognize host (input fs .build)
  guard (Numbers.complete ops)
  Flow.finish (m := Numbers.machine ops) 8000 (Numbers.Tests.begin ops)

theorem numericPath {fs a} (ok : numericAnswer fs = some a) :
    ∃ ops, Numbers.recognize host (input fs .build) = some ops ∧ Numbers.complete ops ∧
      (Flow.runtime (Numbers.runtime ops) []).may (Flow.initial [] [])
        (.finite a.output a.result a.shared) := by
  obtain ⟨ops,found,rest⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨ops,found,?_⟩
  simp [guard] at rest
  split at rest
  · rename_i h
    exact ⟨h,Numbers.Tests.begin ops,rfl,.inl (Flow.observed rest)⟩
  · contradiction

-- Never interpret a missing dependency as execution. In particular a
-- prepared directory may lack an installed collection that ordinary
-- builds can read. Query errors also have no positive observation.
def negative : Extension.Result → Bool
  | .earlier .missing | .earlier .query => true
  | _ => false

def priorReplay (fs : Files) : Option Flow.Answer := do
  let route ← prior fs
  guard (!negative route)
  match route with
  | .earlier .rows => rowAnswer fs
  | .earlier .numbers => numericAnswer fs
  | .earlier .calls | .earlier .package => earlier fs
  | _ => none

theorem positive {fs a} (ok : priorReplay fs = some a) :
    ∃ route, prior fs = some route ∧ negative route = false := by
  obtain ⟨route,found,rest⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨route,found,?_⟩
  cases h : negative route
  · rfl
  · simp [h,guard,failure] at rest

def fixture (text : String) : Files := [("main.thor",text)]

theorem contracts :
    priorReplay (fixture (include_str "fixtures/contract_rows/main.thor")) = some (Tests.printed ["17"]) ∧
    priorReplay (fixture (include_str "fixtures/row_contracts/main.thor")) = some (Tests.printed []) ∧
    priorReplay (fixture (include_str "fixtures/row_results/main.thor")) = some (Tests.printed ["17"]) := by
  decide +kernel

theorem arithmetic :
    priorReplay (fixture (include_str "fixtures/numbers/whole.thor")) = some (Tests.printed ["40 11 10"]) := by
  decide +kernel

-- The closed file store omits this dependency. This tests a property
-- of that store, not the installation or the validity of the program.
def absent : Files :=
  [("demo.thor","package main\nimport \"core:fmt\"\nimport \"missing_local\"\nmain :: proc() { fmt.println(1) }\n")]

theorem absentPackage :
    prior absent = some (.earlier .missing) ∧ priorReplay absent = none ∧
    priorReplay absent ≠ some (Tests.printed []) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Compare
