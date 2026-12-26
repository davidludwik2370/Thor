import P3RowMachine
import P3FlowChecks

/- Calls through the package interface and calls from main both use
   the same binder lookup, body paths and operations. All ownership is
   obtained from the caller's live object table. A raw pointer or slice
   header by itself is not evidence of ownership. -/
namespace Production.Standard.Contracts.Rows.Caller
open PartC
set_option autoImplicit false

def spelling : Contracts.Shape → String
  | .flat => "[]int"
  | .emptySlot => "^[]int"
  | .rows => "[][]int"
  | .list => "^[dynamic][]int"

def signature (p : Procedure) : List String × List String :=
  (p.parameters.map (fun k => ((Contracts.lookup p.env.storage k).map
    (fun v => spelling v.shape)).getD "bool"),
    if p.env.returning.isSome then ["bool"] else [])

def owned (h : Heap) (r : Ref) (length : Nat) : Option Window := do
  let t ← h.shared.owners.lookup r
  let w : Window := ⟨r,length,true,t⟩
  guard (Flow.endable h w)
  return w

def header (h : Heap) (v : Value) (width : Nat) : Option (Nat × Window) := do
  guard (v.bits.length == 16 && v.bits.all (· < 256))
  let [(0,r)] := v.references | none
  let n := (Pilot.decode {v with bits := v.bits.drop 8}).toNat
  guard (n > 0 && n*width < 2^63)
  return (n,← owned h r (n*width))

def pointer (h : Heap) (v : Value) (width : Nat) : Option (Window × Value) := do
  guard (v.bits.length == 8 && v.bits.all (· < 256))
  let [(0,r)] := v.references | none
  let dst : Window := ⟨r,width,true,none⟩
  let (block,offset) ← readable h dst 0 width
  return (dst,bytesAt 8 block offset width "")

structure Boundary where
  check : Frame := {}
  runtime : Cursor := {todo := []}
  claimed : List Ref := []
  outputs : List (Site × Window) := []

def Boundary.reserve (b : Boundary) (w : Window) : Option Boundary := do
  guard (!b.claimed.contains (origin w.base))
  return {b with claimed := origin w.base::b.claimed}

def Boundary.rows (h : Heap) (b : Boundary) (key : Site) (w : Window) (n : Nat) :
    Option Boundary := do
  let (block,off) ← readable h w 0 (n*16)
  let initial ← b.reserve w
  let base := {initial with runtime := initial.runtime.bind key w}
  (List.range n).foldlM (fun state i => do
    let (_,row) ← header h (bytesAt 8 block (off+i*16) 16 "[]int") 8
    let fresh ← state.reserve row
    return {fresh with runtime.children := ((key,i),row)::fresh.runtime.children}) base

def supply (h : Heap) (b : Boundary) (key : Site) (shape : Contracts.Shape)
    (v : Value) : Option Boundary := do
  guard (v.ty == spelling shape)
  match shape with
  | .flat =>
    let (_,w) ← header h v 8
    let fresh ← b.reserve w
    return {fresh with check := b.check.put key (.owner false), runtime := b.runtime.bind key w}
  | .rows =>
    let (n,w) ← header h v 16
    let full ← b.rows h key w n
    return {full with check := b.check.put key (.table n true)}
  | .emptySlot =>
    let (dst,old) ← pointer h v 16
    guard (old.references.isEmpty && old.bits.all (· == 0))
    let fresh ← b.reserve dst
    return {fresh with check := b.check.put key .vacant, outputs := (key,dst)::b.outputs}
  | .list =>
    let (dst,old) ← pointer h v 24
    guard (old.bits.all (· < 256))
    let n := (Pilot.decode {old with bits := (old.bits.drop 8).take 8}).toNat
    let cap := (Pilot.decode {old with bits := old.bits.drop 16}).toNat
    guard (n ≤ cap && cap*16 < 2^63)
    let fresh ← b.reserve dst
    let t ← if cap == 0 then do
        guard (old.bits.all (· == 0) && old.references.isEmpty)
        pure fresh
      else do
        let [(0,r)] := old.references | none
        fresh.rows h key (← owned h r (cap*16)) n
    return {t with check := b.check.put key (.list n cap),outputs := (key,dst)::b.outputs}

def boundary (p : Procedure) (args : List Value) (shared : Shared) : Option Boundary := do
  guard (args.length == p.parameters.length)
  let heap := Authority.enter shared args
  (p.parameters.zip args).foldlM (fun b (k,v) => do
    if let some x := Contracts.lookup p.env.storage k then
      supply heap b x.binder x.shape v
    else
      let key ← p.env.flags.lookup k
      let .flag bit ← Calls.decode .bool v | none
      return {b with check.flags := (key,bit)::b.check.flags}) {}

def resultSlots (b : Boundary) (state : Frame) :=
  b.outputs.filterMap fun (key,w) =>
    match state.vars.lookup key with
    | some (.owner true) => some (key,w,none)
    | some (.list n _) =>
      if b.check.vars.lookup key == state.vars.lookup key then none else some (key,w,some n)
    | _ => none

def enter (p : Procedure) (b : Boundary) : Option (List Cursor) := do
  let actual := p.env.storage.map fun v => (v.binder,(⟨v.binder,v.binder⟩ : Use))
  let flags := p.env.flags.map fun (_,key) => (key,Flag.value key)
  let .ok outcomes := call b.check ⟨p.atContract,actual,flags,p.env.storage,← exits p⟩ | none
  outcomes.mapM fun (bit,state) => do
    let answer ← if p.env.returning.isSome then do
        let v ← Calls.encode (.flag bit)
        pure [v]
      else pure []
    return {b.runtime with todo := state.code.reverse,results := answer,slots := resultSlots b state}

def invoke (helpers : Helpers) : Entry := fun name args heap => do
  let p ← helpers.lookup name
  enter p (← boundary p args heap)

def runtime (helpers : Helpers) (scripts : List (List Op)) : Flow.Runtime :=
  let sigs := helpers.map fun (k,p) => (k,"proc",signature p)
  let abi : Public := ⟨["main"],[],sigs ++ [("main","proc",[],[])],[]⟩
  ⟨machine scripts (invoke helpers),abi,fun _ _ => True⟩

end Production.Standard.Contracts.Rows.Caller
