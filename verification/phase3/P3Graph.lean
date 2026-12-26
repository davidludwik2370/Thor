import P3Plan

/- Supported record graphs have a signed payload followed by named
   pointers to records of their own type. Zero bits in pointer fields
   stand for the separate provenance entries in Value.references.
   Snapshot the reachable cells first. Allocate all destinations before
   patching any pointers. Destruction rediscovers the *current* graph. -/
namespace Production.Standard.Graph
open PartC
open ThorInput (Bytes)
set_option autoImplicit false

abbrev Cells := List (Ref × Value)
abbrev Moved := List (Ref × Ref)

def node (size : Nat) (x : BitVec 64) : Value :=
  ⟨"record",(Pilot.encode x).bits ++ List.replicate (size-8) 0,[]⟩

def pointer (r : Ref) : Value := ⟨"pointer",List.replicate 8 0,[(0,r)]⟩

-- The slot identifies the allocation site, never the dynamic identity.
-- All root and child allocations use their own generation and the same
-- ticket convention. A field load itself conveys no deletion authority.
def view (size : Nat) (r : Ref) : Window := ⟨r,size,true,none⟩
def owner (size : Nat) (r : Ref) : Window := ⟨r,size,true,some r.object⟩

def relocate (m : Moved) (r : Ref) : Option Ref := do
  let dest ← m.lookup (origin r)
  return {dest with offset := r.offset}

def patch (m : Moved) (v : Value) : Option Value := do
  let links ← v.references.mapM fun (i,r) => do return (i,← relocate m r)
  return {v with references := links}

def rebuild (m : Moved) (cells : Cells) : Option Cells :=
  cells.mapM fun (r,v) => do return (← relocate m r,← patch m v)

structure Scan where
  pending : List Ref
  saved : Cells := []

def Scan.remember (t : Scan) (r : Ref) (v : Value) : Scan :=
  ⟨(Authority.handles v).map origin ++ t.pending,(r,v)::t.saved⟩

inductive Goal where
  | copy (dst : Nat)
  | dispose

inductive Access where
  | fetch (dst : Nat)
  | write (x : BitVec 64)
  | alias (dst : Nat)

inductive Work where
  | follow (start : Option Ref) (path : List Nat) (act : Access)
  | scan (root : Ref) (goal : Goal) (task : Scan)
  | reserve (root : Ref) (dst : Nat) (all : Cells) (remaining : Cells) (mapping : Moved)
  | fill (newRoot : Ref) (dst : Nat) (remaining : Cells)
  | free (remaining : Cells)

-- Neither a caller-provided owner list nor a second view of the heap.
-- Each transition sees storage exclusively through Flow instructions.
structure Resume (S : Type) where
  again : Work → S
  done : S
  bind : Nat → Option Ref → S
  number : Nat → BitVec 64 → S

def issue {S : Type} (p : Site) (size : Nat) (k : Resume S) : Work → Flow.Instruction S
  | .follow fromRef path act =>
    match path,act,fromRef with
    | [],.alias dst,r => .advance p none (k.bind dst r)
    | _,_,none => .load p ⟨⟨0,0,0⟩,0,true,none⟩ 0 8 "invalid" fun _ => k.done
    | off::rest,_,some r =>
      .load p (view size r) off 8 "pointer" fun v =>
        k.again (.follow (v.references.lookup 0) rest act)
    | [],.fetch dst,some r =>
      .load p (view size r) 0 8 "int" fun v => k.number dst (Pilot.decode v)
    | [],.write value,some r => .store p (view size r) 0 (Pilot.encode value) k.done
  | .scan root goal t =>
    match t.pending with
    | [] =>
      match goal with
      | .copy dst => .advance none none (k.again (.reserve root dst t.saved t.saved []))
      | .dispose => .advance none none (k.again (.free t.saved))
    | r::rs =>
      let tail := {t with pending := rs}
      if (t.saved.lookup r).isSome then
        .advance none none (k.again (.scan root goal tail))
      else
        .load p (view size r) 0 size "record" fun v =>
          k.again (.scan root goal (tail.remember r v))
  | .reserve root dst all ((r,_)::more) mapping =>
    .allocate p dst dst (node size 0) fun w =>
      k.again (.reserve root dst all more ((r,w.base)::mapping))
  | .reserve root dst all [] mapping =>
    match relocate mapping root,rebuild mapping all with
    | some root',some values => .advance none none (k.again (.fill root' dst values))
    | _,_ => .stop (.failed "incomplete source graph")
  | .fill root dst [] => .advance p none (k.bind dst (some root))
  | .fill root dst ((r,v)::xs) =>
    .store p (view size r) 0 v (k.again (.fill root dst xs))
  | .free [] => .advance p none k.done
  | .free ((r,_)::xs) => .release p (owner size r) (k.again (.free xs))

end Production.Standard.Graph
