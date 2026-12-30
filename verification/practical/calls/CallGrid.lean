import CallBoundaryChecks
import CallWorkerChecks
import CallRecursiveChecks

namespace Practical.Calls.Grid
open PartC Production Production.Standard
open Practical.Cleanup Program Cases Example
set_option autoImplicit false

def bit (i n : Nat) := i.testBit n

def targets (i : Nat) :=
  let a := Targets.Expr.literal (some (key 1))
  let b := if bit i 2 then Targets.Expr.literal none else .literal (some (key 2))
  let choice := if bit i 1 then a.choose b else a
  let captured := Targets.Expr.bind choice
    (.bind (.slot 0) (.bind (.literal (some (key 3))) (.slot (if bit i 7 then 0 else 1))))
  let expr := if bit i 3 then captured.choose .unknown else captured
  let nodes := (if bit i 5 then [node 1] else []) ++
    (if bit i 6 then [node 2] else []) ++ (if bit i 8 then [node 3] else [])
  Graph.checked (catalog nodes) {use with expr,active := bit i 0,guarded := bit i 4}

def payments (n i : Nat) :=
  let arena := if bit i 5 then 1 else n
  let release := Order.Code.action (Action.release dest (some arena))
  let tail := seq [if bit i 0 then release else .skip,
    if bit i 1 then later dest else .skip,
    if bit i 2 then touch dest else .skip,
    if bit i 3 then publish [dest] else .skip]
  let cont := if bit i 4 then Order.Code.choose (free dest) tail else tail
  Dispatch.check both {use with expr := .literal (some (key n))}
    (if bit i 6 then expired else args) (caller cont)

def inputs (i : Nat) :=
  let h := if bit i 0 then expired else if bit i 1 then Boundary.stale else args
  let operation := fun k => if bit i k then Boundary.lateRead else Boundary.idle
  let reader := fun k => {operation k with inspected := !(bit i 4)}
  let group := Boundary.pair (reader 2) (reader 3)
  Dispatch.check group {use with expr := if bit i 5 then .unknown else captured}
    h {caller .skip with entry := h.heap}

def steps (i : Nat) :=
  let rs := Table.Row.mk false Recursive.Phase.live Recursive.Phase.reused
  let entries := (Recursive.entries.zipIdx.filter fun p => bit i p.2).map Prod.fst
  let rows := if bit i 4 then rs::entries else entries
  Table.certify (Recursive.handlers (bit i 5) (bit i 6)) Recursive.fixed 2 rows
    false Recursive.Phase.live

def lines : IO Unit := do
  for i in [:512] do
    IO.println s!"targets {i} {targets i}"
  for n in [1:3] do
    for i in [:128] do
      IO.println s!"payment {n} {i} {payments n i}"
  for i in [:64] do
    IO.println s!"input {i} {inputs i}"
  for i in [:128] do
    IO.println s!"recursive {i} {steps i}"
  for a in [:6] do
    for b in [:6] do
      for c in [:6] do
        for d in [:6] do
          let ok := Jobs.done [Jobs.interval 1 a b,Jobs.interval 2 c d .inlineHere,
            .wait 1 false,.wait 2 false]
          IO.println s!"ranges {a} {b} {c} {d} {ok}"

end Practical.Calls.Grid

#eval Practical.Calls.Grid.lines
