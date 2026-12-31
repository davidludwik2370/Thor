import HChecks

namespace Practical.Hardening.Grid
open Practical.Hardening Practical.Hardening.Controls ThorShipReads ThorShipStore
set_option autoImplicit false

def arm (n k : Nat) :=
  let copy := Storage.step initial (.copy 2 (if n.testBit k then 1 else 0))
  Storage.step copy (.drop (if n.testBit (k+2) then 1 else 0))

def lifetime (n : Nat) :=
  let work : List Storage.Action := [.copy 3 2, .grow 2 (n.testBit 4)]
  let refresh := if n.testBit 5 then [Storage.Action.copy 3 2] else []
  let close := if n.testBit 6 then [Storage.Action.drop 2] else []
  let read := [Storage.Action.inspect 3]
  let pending := if n.testBit 7 then read ++ close else close ++ read
  Storage.check (work ++ refresh ++ pending.reverse) [arm n 0, arm n 1]

def transfer (n : Nat) :=
  let a := n % 4
  let b := n / 4 % 4
  let slots := [some a, if n.testBit 4 then some 5 else none, some b]
  let released := (if n.testBit 5 then [a] else []) ++ (if n.testBit 6 then [b] else [])
  let sent := (if n.testBit 7 then [a] else []) ++ (if n.testBit 8 then [b] else [])
  Summary.valid 2 [true,false,true] slots && Summary.paid slots released sent

def callbacks (n : Nat) :=
  let get := fun i => if n.testBit (i+1) then none else some (n / 2^i % 2)
  let table := [some 1,get 0,get 2]
  let updated := table.set (if n.testBit 6 then 2 else 1) (get 4)
  let i := if n.testBit 7 then 1 else 0
  let saved := Dispatch.atIndex table 1 2 i
  let current := Dispatch.atIndex updated 1 2 i
  let target := if n.testBit 8 then .choose saved current else if n.testBit 9 then saved else current
  Dispatch.verifyCall updated (.bind target (.slot 0)) [true] casesFor

def stages (n : Nat) :=
  let deps := fun i => [0,1,2].filter (fun j => n.testBit (3*i+j))
  Stage.helper [0,1,2] deps [0] (fun i => !(n.testBit (9+i)))

-- Every subset of a two-node graph, including missing roots and edges.
def partialGraph (n : Nat) :=
  let nodes := [0,1].filter (fun j => n.testBit (4+j))
  let deps := fun i => [0,1].filter (fun j => n.testBit (2*i+j))
  let ok := fun i => !(n.testBit (6+i))
  let roots := if n.testBit 8 then [1] else [0]
  (Stage.helper nodes deps roots ok).toNat + 2*(Cache.entire ⟨nodes,deps,roots⟩ ok).toNat

def history (n : Nat) :=
  let w : World := fun q =>
    if q = dep && n.testBit 0 then none else
    if q = dep && n.testBit 1 then after q else
    if q = .file "." "a" && n.testBit 2 then some .missing else before q
  let events : List Event := [.write 0 key before (!(n.testBit 3)),.pending,.interrupt,
    .relocate 1 0, if n.testBit 4 then .evict 0 else .evict 1]
  let k : Key := if n.testBit 5 then (.scope,"a") else key
  let i := n / 64 % 2
  let store := events.foldl (ThorShipStore.step nested) []
  let answer := Cache.resume nested packet events i k w
  (probe store i k w).isSome.toNat * 3 + (answer.elim 2 Bool.toNat)

def edits (n : Nat) :=
  let raw := [10,11,12,13,14,15]
  let a := n % 3
  let b := 4 + n / 3 % 3
  let x := List.replicate (n / 9 % 4) 7
  let y := List.replicate (n / 36 % 4) 9
  let batch : Edit.Batch := [(a,2,x),(4,b,y)]
  let plan := ThorPrintSplice.plan batch
  let lo := 2 + Edit.shift 2 true plan
  let hi := 4 + Edit.shift 4 false plan
  let bytes := Edit.descending raw batch
  s!"{lo} {hi} {bytes}"

def emit (label : String) (size : Nat) (test : Nat → Bool) : IO Unit := do
  for i in [:size] do IO.println s!"{label} {i} {(test i).toNat}"

#eval show IO Unit from do
  emit "life" 256 lifetime
  emit "transfer" 512 transfer
  emit "callback" 1024 callbacks
  emit "stage" 4096 stages
  for i in [:512] do IO.println s!"partial {i} {partialGraph i}"
  for i in [:128] do IO.println s!"history {i} {history i}"
  for i in [:144] do IO.println s!"edit {i} {edits i}"

end Practical.Hardening.Grid
