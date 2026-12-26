import ThorSemanticBoundary

open ThorSemanticSites ThorSemanticProgram
open ThorSemanticEffects (window refOf resolved)
set_option maxRecDepth 32000
set_option maxHeartbeats 65000000

-- Checked independently of the serializer and the native observer.
example : window (.ticket ⟨4,7,.scalar 0,2,5,true⟩) 1 3 =
    some (.borrow ⟨4,7,.scalar 0,3,2,true⟩) := by decide +kernel
example : window (.borrow ⟨4,7,.scalar 0,2,5,true⟩) 1 6 = none := by decide +kernel
example : window (.ticket ⟨4,7,.scalar 0,2,5,true⟩) 5 4 = none := by decide +kernel

def callSite (f : File) : Option Nat :=
  (List.range f.w.length).find? (fun i =>
    (branchCall f i).any (fun x => kind f x.1 == "Call" &&
      (ThorFrontResolve.edge f.l x.1 "callee").any (fun k => name f k == "sink")))

def verdict (bytes : List Nat) (sel : String) : String := Id.run do
  let some f := openFile "main.thor" bytes | return "unsupported"
  let some q := (match sel with
    | "writes" => some Query.writes
    | "pure" => ((List.range f.w.length).find? (fun i => kind f i == "Procedure")).map Query.pureBody
    | _ => (callSite f).map Query.transfer) | return "no query"
  match gate "main.thor" bytes q (fun _ => 37) with
  | none => return "unsupported"
  | some (.ok n) => return toString n
  | some (.error (phase,e)) =>
    let short := fun s => ((reprStr s).splitOn ".").getLast!
    return short phase ++ "/" ++ ((reprStr e.reason).splitOn ".").getLast! ++ "@" ++
      toString e.site.first ++ "-" ++ toString e.site.last ++ "/" ++ toString e.origin.first

-- Supply alternative external frames to the same parsed call. The caller
-- projection itself starts without ambient jobs or loans.
def framesAgree (bytes : List Nat) : Option Bool := do
  let f ← openFile "main.thor" bytes
  let (call,_) ← branchCall f (← callSite f)
  let (d,_) ← target f (← ThorFrontResolve.edge f.l call "callee")
  let (a::_) ← group f call "args" | none
  let r := refOf (← resolved f a)
  let h : ThorRegions.Heap := fun i =>
    ⟨r.epoch,r.kind,r.size,r.size,i == r.slot,true⟩
  let ok := fun e => (ThorSemanticContract.decideCall f d call h e).map Except.toOption
  let jobs := fun i wr done => ok {workers := [⟨1,i,wr,done⟩]}
  let seen ← ok {}
  let some zs := seen | none
  return zs.map (·.status) == [true,false] &&
    (← jobs r.slot true true).isSome && (← jobs (r.slot+1) true false).isSome &&
    (← jobs r.slot true false).isNone && (← jobs r.slot false false).isNone &&
    (← ok {loans := [(r,false)]}).isNone && (← ok {loans := [(r,true)]}).isNone

def footprint (img : ThorFrontDiscovery.Image) (depth : Nat) : Option (Nat × Nat × List Nat) := do
  let (w,_,_,_) ← ThorSemanticBoundary.derive true img "input" [] 80 32 12
  let abi ← ThorSemanticLayout.target img
  let (k,_) ← w.records.head?
  let t := ThorFrontInfer.Ty.atom k false
  let ans ← ThorSemanticLayout.layout true abi w depth t
  guard (ThorSemanticLayout.layout false abi w depth t == some ans)
  return (ans.1.bytes,ans.1.alignment,ans.2.map (·.byte))

def scanPhase (bytes : List Nat) : String :=
  match scan "main.thor" bytes with
  | none => "unsupported"
  | some (.ok ()) => "accepted"
  | some (.error (p,_)) => ((reprStr p).splitOn ".").getLast!

def namedPair (img : ThorFrontDiscovery.Image) : Option Bool := do
  let (_,_,_,table) ← ThorSemanticBoundary.derive true img "input" [] 80 32 12
  let [(_,slots)] := table.filter fun row => row.2.length == 2 | none
  let [(a,x),(b,y)] := slots | none
  return a.label.map (·.text) == some (ThorInput.word "first") &&
    b.label.map (·.text) == some (ThorInput.word "second") &&
    x.bytes == 4 && y.bytes == 8 && x.alignment == 4 && y.alignment == 8

-- An actual joint witness for sameFile. Include a mutable write in
-- main and a checked pure return so neither check list is empty.
def joint : Bool := Id.run do
  let raw := ThorInput.word "package main\nf :: fn() -> int { return 1 }\nmain :: proc() { x := f(); x = 2 }\n"
  let img : ThorFrontDiscovery.Image := ⟨[⟨"input","main.thor",raw⟩],[],[],"darwin","arm64",false⟩
  let some (w,_,[some (idx,d)],_) :=
    ThorSemanticBoundary.derive true img "input" [] 80 32 12 | return false
  let [h] := w.catalog.hs | return false
  let some f := openFile h.source.name h.source.raw | return false
  let some (.ok ()) := scan h.source.name h.source.raw | return false
  return h.active && h.source.raw == raw && idx.packet == f.arena.1.1 &&
    d == f.d && (requests f).length == 2 && (directWrites f).length == 1

#guard joint
#guard (ThorFrontStructure.paths [("A",⟨[],[⟨"_",.atom "int" false,false⟩]⟩)]
  "_" 2 (.atom "A" false)).isNone
