import P3GeneralSourceShareRead

/- The pool is indexed by exact ground type. Its existing shape index
   separates the layers of a retained child chain inside that pool.
   Locations in the caller contain copies of keys, never payloads.
   Consequently a change of binding, permission or call depth cannot
   create a new ticket. -/
namespace Production.Standard.General.Source.Raw.Sharing
open PartC (Site Callee Value Ref)
open Resolved.Core
open Tickets (Pool Handle)
set_option autoImplicit false

def Family.shape (f : Family) : Tickets.Shape :=
  let base := match f.base with
    | .pointer .. => Tickets.Base.slice
    | .native "bool" => .bool
    | _ => .int
  ⟨base,f.depth⟩

inductive Datum where
  | ordinary (value : Item)
  | token (family : Family) (role : VetTickets.Kind) (ticket : Handle)

def Datum.fits : TypeOf → Datum → Bool
  | .handle t k,.token u j h => t == u && k == j && h.all (·.ticket.kind == k)
  | .value _,.ordinary _ => true
  | _,_ => false

structure Store where
  heap : Heap
  pools : List (Ground × Pool) := []
  locals : List (Callee × Datum) := []

def Store.pool (s : Store) (f : Family) := (s.pools.lookup f.base).getD {}

def Store.update (s : Store) (f : Family) (pool : Pool) : Store :=
  {s with pools := (f.base,pool)::s.pools.filter (·.1 != f.base)}

def Store.assign (s : Store) (key : Callee) (value : Datum) : Store :=
  {s with locals := (key,value)::s.locals.filter (·.1 != key)}

theorem copies (s : Store) (key : Callee) (v : Datum) (f : Family) :
    (s.assign key v).locals.lookup key = some v ∧ (s.assign key v).pool f = s.pool f :=
  ⟨by simp [Store.assign],rfl⟩

theorem sameBase (s : Store) (f : Family) (p : Pool) :
    (s.update f p).pool f = p := by simp [Store.pool,Store.update]

theorem differentBase (s : Store) (f g : Family) (p : Pool) (neq : f.base ≠ g.base) :
    (s.update f p).pool g = s.pool g := by
  unfold Store.pool Store.update
  simp only [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm neq)]
  suffices ∀ xs : List (Ground × Pool),
      (xs.filter (·.1 != f.base)).lookup g.base = xs.lookup g.base by rw [this]
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x.1 = f.base
    · simp [List.lookup,eq,ih,beq_eq_false_iff_ne.mpr (Ne.symm neq)]
    · simp [List.lookup,eq,ih]

-- Missing evidence and a trap have different results. In particular
-- a failing release cannot roll back an earlier successful store.
abbrev Fault := Site × String
abbrev Action (α : Type) := ExceptT Fault (StateT Store Option) α

def missing {α : Type} : Action α := ExceptT.mk fun _ => none

def require {α : Type} (x : Option α) : Action α :=
  match x with | none => missing | some v => pure v

def stop {α : Type} (p : Site) (why : String) : Action α := throw (p,why)

-- Allocation and graph actions are separate premises. They receive
-- the heap but have no write access to the ticket book or caller slots.
-- Capacity of the hidden pool arrays is a premise. A query cannot edit
-- any value in the caller heap or unpin an existing payload.
inductive Need where
  | cell | ticket
  deriving DecidableEq

abbrev Memory (α : Type) := Heap → Option (Except String α × Heap)

structure Support where
  room : Site → Family → Need → Store → Option (Except String Unit)
  clone : Ground → Ref → Memory Ref
  release : Ground → Ref → Memory Unit
  slice : Ground → Ref → Memory Item

def reserve (io : Support) (p : Site) (f : Family) (need : Need) : Action Unit := do
  match ← require (io.room p f need (← get)) with
  | .ok () => return ()
  | .error why => stop p why

def memory {α : Type} (p : Site) (op : Memory α) : Action α := do
  let s ← get
  let (r,h) ← require (op s.heap)
  set {s with heap := h}
  match r with
  | .ok x => return x
  | .error msg => stop p msg

-- A denied request consumes neither a reservation nor a generation.
-- Slot zero is private to the pool operations and is never looked up
-- as a caller variable.
def grant (io : Support) (p : Site) (f : Family) (result : Option (Pool × Handle)) :
    Action Handle := do
  match result with
  | none => stop p "shared handle generations exhausted"
  | some (_,none) => return none
  | some (after,h) =>
    reserve io p f .ticket
    modify fun s => s.update f after
    return h

def issue (io : Support) (p : Site) (f : Family) (ticket : Handle) (k : VetTickets.Kind) :
    Action Handle := do
  grant io p f (((← get).pool f).issue ticket k)

def newCell (io : Support) (p : Site) (f : Family) (child : Handle) (v : Value) :
    Action Handle := do
  reserve io p f .cell
  let pool := (← get).pool f
  if pool.count f.shape ≥ 2^64-1 then stop p "shared handle generations exhausted"
  reserve io p f .ticket
  let s ← get
  let (w,h) := claim s.heap p.2.1 p.2.1 v
  let next := pool.install 0 f.shape child w
  set ({s with heap := h}.update f next)
  return next.atSlot 0

def access (s : Store) (f : Family) (ticket : Handle) (write : Bool) : Option Tickets.Cell := do
  let cell ← ((s.pool f).bind 0 ticket).access 0 write
  guard (cell.shape == f.shape)
  return cell

def raw (w : Window) : Action Value := do
  let (v,i) ← require (readable (← get).heap w 0 w.size)
  if i != 0 || v.bits.length != w.size then missing else return v

def put (w : Window) (v : Value) : Action Unit := do
  let s ← get
  if w.size != v.bits.length then return ← missing
  let h ← require (writeWindow 8 s.heap w 0 v)
  set {s with heap := h}

def reference (v : Value) : Option Ref := do
  let [(0,r)] := v.references | none
  guard (v == Graph.pointer r)
  return r

-- The only recursive release is the parent's private child. Its
-- depth decreases regardless of the number of aliases or callbacks.
def close (io : Support) (p : Site) (base : Ground) : Nat → Handle → Action Unit
  | depth,h => do
    let f : Family := ⟨base,depth⟩
    let pool := (← get).pool f
    if (h.bind pool.cell).isNone then return ()
    let after := pool.close h
    modify fun s => s.update f after.next
    let some (w,child) := after.reclaim | return ()
    match depth with
    | 0 =>
      if graph f then
        let root ← require (reference (← raw w))
        memory p (io.release base root)
      modify fun s => {s with heap := retire s.heap w.base}
    | d+1 =>
      modify fun s => {s with heap := retire s.heap w.base}
      close io p base d child

end Production.Standard.General.Source.Raw.Sharing
