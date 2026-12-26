import P3GeneralSourceServices
import P3TicketHistory

/- The base contains the exact scalar type or the graph pointer type.
   Each additional layer is one separately retained strong handle.
   Working at this boundary avoids giving a user record with the same
   physical fields as Handle any of the library's authority. -/
namespace Production.Standard.General.Source.Raw.Sharing
open VetTickets (Kind)
set_option autoImplicit false

structure Family where
  base : Ground
  depth : Nat := 0
  deriving DecidableEq

def Family.parent (t : Family) := {t with depth := t.depth+1}

inductive TypeOf where
  | value (type : Ground)
  | handle (payload : Family) (kind : Kind)
  deriving DecidableEq

def numeric (t : Ground) := ScalarOp.number t || t == .native "bool"

inductive Operation where
  | create
  | issue (fromKind want : Kind)
  | valid (k : Kind)
  | get (k : Kind)
  | set
  | release (k : Kind)
  | createCopy
  | snapshot (k : Kind)
  | freeSnapshot
  | copySlice (k : Kind)
  | replaceCopy
  | parent
  | child (k : Kind)
  deriving DecidableEq

structure Call where
  family : Family
  op : Operation
  deriving DecidableEq

-- Ports are in formal order. In a child operation the family names
-- the child, so the input must be a guard one layer deeper.
def Call.inputs (d : Call) : List TypeOf :=
  let f := d.family
  match d.op with
  | .create | .createCopy | .freeSnapshot => [.value f.base]
  | .issue k _ | .valid k | .get k | .release k | .snapshot k | .copySlice k => [.handle f k]
  | .set | .replaceCopy => [.handle f .write,.value f.base]
  | .parent => [.handle f .strong]
  | .child k => [.handle f.parent k]

def Call.output (d : Call) : Option TypeOf :=
  let f := d.family
  match d.op with
  | .create | .createCopy | .child _ => some (.handle f .strong)
  | .issue _ k => some (.handle f k)
  | .valid _ => some (.value (.native "bool"))
  | .get _ | .snapshot _ => some (.value f.base)
  | .parent => some (.handle f.parent .strong)
  | .copySlice _ => match f.base with | .pointer false t => some (.value t) | _ => none
  | .release _ | .set | .replaceCopy | .freeSnapshot => none

def labels : String → List String
  | "create" | "free_snapshot" => ["value"]
  | "create_copy" => ["source"]
  | "set" => ["h","value"]
  | "replace_copy" => ["h","source"]
  | _ => ["h"]

def guardKind (k : Kind) := k == .read || k == .write
def graph : Family → Bool
  | ⟨.pointer false _,0⟩ => true
  | _ => false

-- Specialize using the first *formal* argument. Remaining operands
-- receive context from its payload, even when written first.
def choose (name : String) (first : TypeOf) : Option Call := do
  match first with
  | .value t =>
    let f : Family := ⟨t,0⟩
    match name with
    | "create" => do guard (numeric t); return ⟨f,.create⟩
    | "create_copy" => do guard (graph f); return ⟨f,.createCopy⟩
    | "free_snapshot" => do guard (graph f); return ⟨f,.freeSnapshot⟩
    | _ => none
  | .handle f k =>
    match name with
    | "valid" => return ⟨f,.valid k⟩
    | "release" => return ⟨f,.release k⟩
    | "retain" | "downgrade" | "try_read" | "try_write" =>
      guard (k == .strong)
      let want := match name with
        | "retain" => Kind.strong
        | "downgrade" => .weak
        | "try_read" => .read
        | _ => .write
      return ⟨f,.issue .strong want⟩
    | "upgrade" => do guard (k == .weak); return ⟨f,.issue .weak .strong⟩
    | "create_child" => do guard (k == .strong); return ⟨f,.parent⟩
    | "child" =>
      guard (guardKind k)
      let n+1 := f.depth | none
      return ⟨{f with depth := n},.child k⟩
    | "get" =>
      guard (guardKind k && f.depth == 0 && numeric f.base)
      return ⟨f,.get k⟩
    | "set" =>
      guard (k == .write && f.depth == 0 && numeric f.base)
      return ⟨f,.set⟩
    | "snapshot" => do guard (guardKind k && graph f); return ⟨f,.snapshot k⟩
    | "replace_copy" => do guard (k == .write && graph f); return ⟨f,.replaceCopy⟩
    | "copy_slice" =>
      guard (guardKind k && graph f)
      let .pointer false (.slice e) := f.base | none
      guard (numeric e)
      return ⟨f,.copySlice k⟩
    | _ => none

end Production.Standard.General.Source.Raw.Sharing
