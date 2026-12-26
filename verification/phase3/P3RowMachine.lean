import P3RowPlan

/- Row headers in storage contain the actual pointer and length.
   Permission to release a child is tracked separately from those bits.
   A read of a header creates a view and cannot mint an owner. -/
namespace Production.Standard.Contracts.Rows.Caller
open PartC
open Flow (Instruction)
set_option autoImplicit false

inductive Phase where
  | code
  | save (p dst : Site) (i : Nat) (v : Window)
  | print (p : Site) (n : BitVec 64)
  | drop (p : Site) (w : Window)
  | grow (p key : Site) (old : Window) (v : Value)
  | broken

structure Cursor where
  todo : List Op
  cells : List (Site × Window) := []
  children : List ((Site × Nat) × Window) := []
  phase : Phase := .code
  results : List Value := []
  -- For a caller-supplied slot, write back the new header through
  -- the address. A local slot lives in the frame itself.
  slots : List (Site × Window × Option Nat) := []

def Cursor.bind (s : Cursor) (key : Site) (w : Window) :=
  {s with cells := (key,w)::s.cells}

def Cursor.pending (s : Cursor) (k : Phase) := {s with phase := k}

def nextChild (s : Cursor) (p key : Site) (i : Nat) (v : Value) (release : Bool)
    (dst : Site) : Option Cursor := do
  let .view header ← Calls.decode .slice v | none
  let owner ← s.children.lookup (key,i)
  guard (owner.base == header.base && owner.size == header.size)
  if release then return s.pending (.drop p owner)
  return s.bind dst header

def emptyValue (count : Nat) (table : Bool) : Value :=
  ⟨if table then "[][]int" else "[]int",List.replicate (count*(if table then 16 else 8)) 0,[]⟩

def listUpdate (s : Cursor) (p key : Site) (i : Nat) (w : Window) :
    Option (Instruction Cursor) := do
  let table ← s.cells.lookup key
  let header ← Calls.encode (.view w)
  let tail := {s with children := ((key,i),w)::s.children}
  return .store p table (i*16) header tail

def perform (s : Cursor) (op : Op) : Option (Instruction Cursor) := do
  match op with
  | .visit p => return .advance p none s
  | .create p key count table =>
    return .allocate p key.2.1 0 (emptyValue count table) (s.bind key)
  | .populate p key i count n =>
    if count == 0 then return .advance none none s
    let later := {s with todo := .populate p key (i+1) (count-1) n::s.todo}
    return .allocate p p.2.1 0 (emptyValue n false) fun w => later.pending (.save p key i w)
  | .write p key i v =>
    let w ← s.cells.lookup key
    if w.size < 8*(i+1) then return .stop (.trapped p "bounds")
    return .store p w (8*i) (Pilot.encode v) s
  | .show p key i =>
    let w ← s.cells.lookup key
    if w.size < 8*(i+1) then return .stop (.trapped p "bounds")
    return .load p w (8*i) 8 "int" fun v => s.pending (.print p (Pilot.decode v))
  | .grow p key old new =>
    if old == 0 then return .allocate p key.2.1 0 (emptyValue new true) (s.bind key)
    let w ← s.cells.lookup key
    guard (w.size == old*16 && old < new)
    return .load p w 0 w.size "[][]int" fun previous =>
      s.pending (.grow p key w {previous with bits := previous.bits ++ List.replicate ((new-old)*16) 0})
  | .move p src dst i =>
    let w ← s.cells.lookup src
    return .transfer p w fun owner =>
      match i with
      | none => s.bind dst owner
      | some j => s.pending (.save p dst j owner)
  | .row p dst key i =>
    let outer ← s.cells.lookup key
    return .load p outer (i*16) 16 "[]int" fun v =>
      (nextChild s p key i v false dst).getD (s.pending .broken)
  | .release p key => return .release p (← s.cells.lookup key) s
  | .traverse p key i count =>
    if count == 0 then return .advance none none s
    let outer ← s.cells.lookup key
    let later := {s with todo := .traverse p key (i+1) (count-1)::s.todo}
    return .load p outer (i*16) 16 "[]int" fun v =>
      (nextChild later p key i v true key).getD (s.pending .broken)

-- Dynamic-list ABI uses the public data, length and capacity prefix.
-- Allocator state is outside the prefix and a store cannot overwrite it.
def descriptor (w : Window) (n : Nat) : Value :=
  let count := Pilot.encode (BitVec.ofNat 64 n)
  let cap := Pilot.encode (BitVec.ofNat 64 (w.size / 16))
  ⟨"[dynamic][]int",List.replicate 8 0 ++ count.bits ++ cap.bits,[(0,w.base)]⟩

def resume (s : Cursor) : Option (Instruction Cursor) := do
  let k := s.pending .code
  match s.phase with
  | .broken => none
  | .print p n => return .advance p (Blocks.newline n) k
  | .drop p w => return .release p w k
  | .grow p key owner v => return .relocate p owner key.2.1 0 v (k.bind key)
  | .save p dst i w => listUpdate k p dst i w
  | .code =>
    match s.todo with
    | [] =>
      match s.slots with
      | [] => return .stop (.returned s.results)
      | (dst,w,len)::rest =>
        let t := {s with slots := rest}
        let some value := s.cells.lookup dst | return .advance none none t
        if let some n := len then return .store dst w 0 (descriptor value n) t
        return .store dst w 0 (← Calls.encode (.view value)) t
    | x::xs => perform {s with todo := xs} x

def step (s : Cursor) : Instruction Cursor :=
  (resume s).getD (.opaque ("",0,0) none s)

-- Pick a complete, feasible history of Boolean tests and allocation
-- outcomes once. Thereafter all memory accesses are deterministic.
inductive State where
  | start (alternatives : List Cursor)
  | running (control : Cursor)

def embed : Instruction Cursor → Instruction State
  | .stop x => .stop x
  | .advance p o c => .advance p o (.running c)
  | .allocate p i t v k => .allocate p i t v (State.running ∘ k)
  | .load p w i n ty k => .load p w i n ty (State.running ∘ k)
  | .store p w i v c => .store p w i v (.running c)
  | .release p w c => .release p w (.running c)
  | .relocate p w i t v k => .relocate p w i t v (State.running ∘ k)
  | .transfer p w k => .transfer p w (State.running ∘ k)
  | .indirect p f c => .indirect p f (.running c)
  | .opaque p o c => .opaque p o (.running c)

def next : State → Nat → Instruction State
  | .start [],_ => .opaque ("",0,0) none (.start [])
  | .start (x::xs),i => .advance none none (.running ((x::xs)[i]?.getD x))
  | .running s,_ => embed (step s)

abbrev Entry := String → List Value → Shared → Option (List Cursor)

def machine (scripts : List (List Op)) (external : Entry) : Flow.Machine where
  Control := State
  pointerBytes := 8
  positive := by decide
  start
    | .start .. => some (.start (scripts.map fun code => {todo := code}))
    | .invoke name args heap => (external name args heap).map State.start
  next := next

end Production.Standard.Contracts.Rows.Caller
