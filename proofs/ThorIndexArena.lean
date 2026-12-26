import ThorIndexRows

/- The prefix of a syntax payload consumed by the indexing pilot. Use
   separate writer and reader algorithms. The suffix (project metadata,
   source protocol, overrides) is outside the node table. The reader has
   no wire argument and cannot consult a previously reconstructed slot. -/
namespace ThorIndexArena
open ThorInput ThorIndexRoute ThorIndexFrontend ThorIndexRows
open ThorIndexBytes (Example raw)

inductive Piece where
  | number (n : Nat)
  | text (s : String)

open Piece

def counted (xs : List α) (encode : α → List Piece) :=
  number xs.length :: xs.flatMap encode

def pair (s : Span) := [number s.1,number s.2]

def node (n : Row) (ls : Edges Nat) : List Piece :=
  [text n.kind] ++ pair n.span ++ [number (n.parent.map Nat.succ |>.getD 0),
    text n.op,text n.name,number 0,number 0] ++
  counted ls.roles (fun (k,i) => [text k,number i]) ++
  counted n.wire.roles (fun (k,s) => text k :: pair s) ++
  counted ls.groups (fun (k,is) => text k :: counted is (fun i => [number i])) ++
  [number 6] ++ match n.kind with
  | "Declaration" => [number 1,text "immutable",number 1]
  | "Field" => [number 1,text "automatic",number 1]
  | "ProcedureType" => [number 1,text "calling_convention",number 4,text ""]
  | _ => [number 0]

def varint (n : Nat) : Bytes :=
  if n < 128 then [n] else (128 + n % 128) :: varint (n / 128)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def pack : List Piece → List String → Bytes
  | [],_ => []
  | .number n :: rest,dict => varint n ++ pack rest dict
  | .text s :: rest,dict =>
    let id := dict.idxOf s
    if id < dict.length then varint (id*2) ++ pack rest dict
    else varint (id*2+1) ++ varint (word s).length ++ word s ++ pack rest (dict ++ [s])

def write (w : Wire) :=
  pack (counted (w.zip (normalize w)) (fun (n,ls) => node n ls)) []

abbrev Reader := StateT (Bytes × List String) Option

def byte : Reader Nat := fun
  | (b::bs,dict) => if b < 256 then some (b,bs,dict) else none
  | _ => none

def uintAux : Nat → Reader Nat
  | 0 => failure
  | fuel+1 => do
    let b ← byte
    if b < 128 then return b
    return b % 128 + 128 * (← uintAux fuel)

def uint : Reader Nat := do
  let x ← uintAux 10
  guard (x < 2^64)
  return x

def name : Reader String := do
  let tag ← uint
  let (_,dict) ← get
  if tag % 2 == 0 then
    let some s := dict[tag/2]? | failure
    return s
  guard (tag/2 == dict.length)
  let size ← uint
  let (bs,_) ← get
  let data := bs.take size
  guard (data.length == size && data.all (· < 128))
  let s := String.ofList (data.map Char.ofNat)
  set (bs.drop size,dict ++ [s])
  return s

def many (read : Reader α) : Reader (List α) := do
  let n ← uint
  (List.replicate n ()).mapM (fun _ => read)

def span : Reader Span := do return (← uint, ← uint)

-- Only the default metadata actually present in the closed grammar.
def metadata (kind : String) : Reader Unit := do
  guard ((← byte) == 6)
  match kind with
  | "Field" | "Declaration" =>
    guard ((← uint) == 1)
    guard ((← name) == (if kind == "Field" then "automatic" else "immutable"))
    guard ((← byte) == 1)
  | "ProcedureType" =>
    guard ((← uint) == 1)
    guard ((← name) == "calling_convention")
    guard ((← byte) == 4)
    guard ((← name) == "")
  | _ => guard ((← uint) == 0)

structure Cached where
  kind : String
  pos : Span
  parent : Option Nat
  op : String
  ident : String
  roles : List (String × Span)
  links : Edges Nat
  deriving DecidableEq

def readNode : Reader Cached := do
  let kind ← name
  let pos ← span
  let parent ← uint
  let op ← name
  let ident ← name
  guard ((← byte) == 0)
  guard ((← byte) == 0)
  let rs ← many (do return (← name, ← uint))
  let ss ← many (do return (← name, ← span))
  let groups ← many (do return (← name, ← many uint))
  metadata kind
  return ⟨kind,pos,if parent == 0 then none else some (parent-1),op,ident,ss,⟨rs,groups⟩⟩

def read (data : Bytes) : Option (List Cached) := do
  let (ns,rest,_) ← many readNode (data,[])
  guard rest.isEmpty
  return ns

def snapshot (w : Wire) : List Cached :=
  (w.zip (normalize w)).map fun (r,ls) =>
    ⟨r.kind,r.span,r.parent,r.op,r.name,r.wire.roles,ls⟩

def packetOf (data : Bytes) : Option Packet := do
  let ns ← read data
  -- The cache stores numeric list indices, not the original list spans.
  -- unpack consumes only the stored IDs.
  let w := ns.map fun (n : Cached) => Row.mk n.kind n.pos n.parent n.ident n.op 0 ⟨n.roles,[]⟩
  unpack w (ns.map Cached.links)

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

theorem roundtrip (e : Example) :
    read (write (rows e)) = some (snapshot (rows e)) := by
  cases e <;> decide +kernel

theorem restores (e : Example) :
    packetOf (write (rows e)) = some (packet e) := by
  cases e <;> decide +kernel

end ThorIndexArena
