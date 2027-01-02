import HMixedChecks
import HOrderChecks
import HLimitsChecks
import HComposeChecks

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

-- Select an owner, snapshot it, unwind, then operate through an alias.
-- Bit 9 injects an independent bad stopping prefix at the same target.
def handoff (n : Nat) :=
  let src := if n.testBit 0 then 5 else 4
  let other := if n.testBit 1 then 5 else 4
  let late : List Storage.Action := if n.testBit 2 then [.inspect other,.drop other]
    else [.drop other,.inspect other]
  let late := if n.testBit 3 then late ++ [.copy 6 1] else late
  let setup : List Storage.Action := [.copy 2 0,.grow 0 (n.testBit 4)]
  let setup := if n.testBit 5 then setup ++ [.copy 2 0] else setup
  let mode := n / 64 % 8
  let consume : List Storage.Action := match mode with
    | 0 | 3 => [.drop 2]
    | 1 | 2 => [.inspect 2]
    | 4 => [.drop 2,.drop 0]
    | 5 => [.drop 0]
    | 6 => [.inspect 0]
    | _ => []
  let send : Summary.Slots := match mode with
    | 1 | 3 => [some 2]
    | 2 => [some 2,some 0]
    | 6 => [some 0]
    | _ => []
  let path : Returns.Path :=
    ⟨[.create 4,.create 5,.use (.copy 6 src)],late,[some 6,none],setup ++ consume,send⟩
  let stop : List Execution.Op := if n.testBit 9 then [.use (.drop 1)] else [.use (.inspect 1)]
  Cache.siteOK (Linked.site (ReturnChecks.siteWith [path] [stop]))

def emit (label : String) (size : Nat) (test : Nat → Bool) : IO Unit := do
  for i in [:size] do IO.println s!"{label} {i} {(test i).toNat}"

#eval show IO Unit from do
  for i in [:216] do IO.println s!"mixed {i} {MixedChecks.row i}"
  for i in [:384] do IO.println s!"order {i} {OrderChecks.row i}"
  for i in [:512] do IO.println s!"limit {i} {LimitsChecks.row i}"
  emit "bypass" 504 LimitsChecks.jumped
  for i in [:480] do IO.println s!"compose {i} {ComposeChecks.row i}"
  for i in [:360] do IO.println s!"dispatch {i} {SelectionChecks.row i}"
  for i in [:576] do IO.println s!"alias {i} {AliasChecks.row i}"
  for i in [:18] do
    let outcomes := [Growth.Choice.fail,.stay,.move].map (AliasChecks.scalar i)
    IO.println s!"buffer {i} {outcomes}"
  for i in [:336] do IO.println s!"branch {i} {BranchChecks.row i}"
  emit "handoff" 1024 handoff
  emit "life" 256 lifetime
  emit "transfer" 512 transfer
  emit "callback" 1024 callbacks
  emit "stage" 4096 stages
  for i in [:512] do IO.println s!"partial {i} {partialGraph i}"
  for i in [:128] do IO.println s!"history {i} {history i}"
  for i in [:144] do IO.println s!"edit {i} {edits i}"

end Practical.Hardening.Grid
