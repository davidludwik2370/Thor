import P3GeneralSourceServices
import P3GeneralSourcePrerequisites

/- A finite traversal uses one deterministic transition at a time.
   The relation quantifies over all finite derivations. A bound used
   to exhibit one result cannot silently supply a different result. -/
namespace Production.Standard.General.Source.Raw.Objects
open PartC (Site Callee Ref Value)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

variable {σ α : Type}

def visit (next : σ → Option (σ ⊕ α)) : Nat → σ → Option α
  | 0,_ => none
  | n+1,s => do
    match ← next s with
    | .inl t => visit next n t
    | .inr result => return result

def Yields (next : σ → Option (σ ⊕ α)) (s : σ) (r : α) :=
  ∃ n, visit next n s = some r

theorem extend {f : σ → Option (σ ⊕ α)} {s x n}
    (hit : visit f n s = some x) (k : Nat) : visit f (n+k) s = some x := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.succ_add]
    cases eq : f s with
    | none => simp [visit,eq] at hit
    | some v =>
      cases v <;> simp [visit,eq] at hit ⊢
      · exact ih hit
      · exact hit

theorem unique {f : σ → Option (σ ⊕ α)} {s x y} (a : Yields f s x) (b : Yields f s y) :
    x = y := by
  obtain ⟨n,u⟩ := a
  obtain ⟨m,v⟩ := b
  have q := extend v n
  rw [Nat.add_comm] at q
  exact Option.some.inj ((extend u m).symm.trans q)

-- Named types keep the identity selected at the use. Type edges are
-- independent of data edges. Inactive fields and nil pointers are still
-- part of the schema. Missing native layout is different from rejection.
inductive Form where
  | plain (width alignment : Nat)
  | record (fields : List Ground)
  | fixed (len : Nat) (elem : Ground)
  | pointer (elem : Ground)
  | slice (elem : Ground)
  | string (stride : Nat)
  | dynamic (elem : Ground)
  | bounded (len : Nat) (elem : Ground)
  | variants (members : List Ground)
  | table (key value : Ground)
  | unsupported

def children : Form → List Ground
  | .record ts | .variants ts => ts
  | .fixed _ t | .bounded _ t | .pointer t | .slice t | .dynamic t => [t]
  | .table k t => [k,t]
  | _ => []

abbrev Description := Ground → Option Form

def classify (s : Universe) (a : Catalog.Answers) (lookup : Types.Lookup) : Description
  | .native "string" => some (.string 1)
  | .native "string16" => some (.string 2)
  | .native "typeid" | .native "uintptr" | .native "uint" => some (.plain 8 8)
  | .native "rune" => some (.plain 4 4)
  | .native key => do
    if ["rawptr","any","cstring","cstring16"].contains key then return .unsupported
    let size := Scalars.bytes (← Body.reprOf (.native key))
    return .plain size size
  | .pointer true _ | .callable .. => some .unsupported
  | .pointer false t => some (.pointer t)
  | .fixed n t => some (.fixed n t)
  | .slice t => some (.slice t)
  | .dynamic t => some (.dynamic t)
  | .aggregate "fixed-capacity" [("len",.native "int"),("storage",.fixed n t)] => some (.bounded n t)
  | .aggregate "struct" fs => some (.record (fs.map Prod.snd))
  | .aggregate "union" fs => some (.variants (fs.map Prod.snd))
  | .map k v => some (.table k v)
  | ty@(.declared k) => do
    let d ← declared s a k.1
    guard ((header d.value).kind == "StructType" && (details d.value).attributes.isEmpty &&
      ((header d.value).wire.roles.lookup "align").isNone)
    let (_,row) ← Types.rowOf lookup ty
    return .record (row.columns.map Types.Column.type)
  | _ => none

structure Schema where
  todo : List Ground
  seen : List (Ground × Form) := []

-- No incoming value participates in this traversal. The source describes
-- the entire recursive schema even when an actual descriptor is empty.
def expand (read : Description) (q : Schema) :
    Option (Schema ⊕ Option (List (Ground × Form))) := do
  match q.todo with
  | [] => return .inr (some q.seen)
  | t::rest =>
    if (q.seen.lookup t).isSome then return .inl {q with todo := rest}
    let f ← read t
    if let .unsupported := f then return .inr none
    return .inl ⟨rest ++ children f,(t,f)::q.seen⟩

structure Size where
  bytes : Nat
  align : Nat
  deriving DecidableEq

structure Info where
  form : Form
  size : Size
  -- Offsets apply only to immediate record fields, in declaration order.
  offsets : List Nat := []

abbrev Table := List (Ground × Info)

def recordSize (members : List Size) : Size × List Nat :=
  let (total,alignment,xs) := members.foldl (fun (offset,alignment,xs) f =>
    let start := Calls.align offset f.align
    (start+f.bytes,max alignment f.align,start::xs)) (0,1,[])
  (⟨Calls.align total alignment,alignment⟩,xs.reverse)

-- The outer pointer layout is independent of the pointed-to type.
-- Only inline members can postpone a layout decision.
def layout (known : Table) (f : Form) : Option Info := do
  match f with
  | .plain n a => return ⟨f,⟨n,a⟩,[]⟩
  | .pointer _ => return ⟨f,⟨8,8⟩,[]⟩
  | .slice _ | .string _ => return ⟨f,⟨16,8⟩,[]⟩
  | .dynamic _ => return ⟨f,⟨40,8⟩,[]⟩
  | .fixed n e =>
    let z := (← known.lookup e).size
    return ⟨f,⟨n*z.bytes,z.align⟩,[]⟩
  | .record ts =>
    let members ← ts.mapM fun t => do return (← known.lookup t).size
    let (size,offsets) := recordSize members
    return ⟨f,size,offsets⟩
  | _ => none

def layouts (schema : List (Ground × Form)) : Option Table := do
  let table := schema.foldl (fun (known : Table) _ =>
    schema.foldl (fun rows (t,f) =>
      if (rows.lookup t).isSome then rows else
      match layout rows f with
      | some info => (t,info)::rows
      | none => rows) known) []
  guard (table.length == schema.length)
  return table

end Production.Standard.General.Source.Raw.Objects
